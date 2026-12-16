#!/usr/bin/env python3
"""K3 saturation calibration: X = Kum(E_i x E_i), step 1.

Exact integer/rational arithmetic only (no floating point in any claim).

Produced divisor set (20 classes):
  e_p   : exceptional (-2)-curves over the 16 two-torsion points p of
          A = E_i x E_i, E_i = C/(Z + iZ);
  C_1..C_4 : strict transforms in X of the (-1)-invariant elliptic curves
          F1 = E_i x {0}, F2 = {0} x E_i, D = diagonal, G = graph of [i].

Intersection inputs (derived in README.md):
  * e_p . e_q = -2 delta_pq (disjoint exceptional curves);
  * e_p . C_j = 1 if p lies on the j-th curve, else 0;
  * C_i . C_j = (D_i . D_j on A  -  #{common 2-torsion points}) / 2,
    from the degree-2 quotient map Bl_{A[2]}(A) -> X.
    On A: each D_j is elliptic with K_A = 0, so D_j^2 = 0;
    F1.F2 = F1.D = F1.G = F2.D = F2.G = 1 (one transverse point);
    D.G = deg(1 - i) = Norm(1 - i) = 2.

Target: |disc NS(X)| = disc T_X = 16, since T_X = T_A(2) (literature)
and T_A = diag(2, 2) (derived in README from the NS(A) Gram determinant
-4 plus evenness), so T_X = diag(4, 4).  Sign of disc NS(X) is
(-1)^{19} = -1 from signature (1, 19), hence disc NS(X) = -16.

Saturation audit: det(Gram_produced) / disc NS(X) must be m^2 with
m = [NS(X) : produced sublattice].
"""
from fractions import Fraction
from itertools import product
from math import isqrt


def det_bareiss(M):
    """Exact determinant of an integer matrix (fraction-free Bareiss)."""
    n = len(M)
    A = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            piv = next((r for r in range(k + 1, n) if A[r][k] != 0), None)
            if piv is None:
                return 0
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
            A[i][k] = 0
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def signature(M):
    """Exact signature (n_pos, n_neg, n_zero) by rational congruence."""
    A = [[Fraction(x) for x in row] for row in M]
    n = len(A)
    pos = neg = 0
    for k in range(n):
        # find a nonzero diagonal pivot in the remaining block; if all zero
        # but some off-diagonal is nonzero, add a row/col to create one.
        piv = next((r for r in range(k, n) if A[r][r] != 0), None)
        if piv is None:
            pair = next(((r, s) for r in range(k, n) for s in range(k, n)
                         if r != s and A[r][s] != 0), None)
            if pair is None:
                break
            r, s = pair
            for j in range(n):
                A[r][j] += A[s][j]
            for i in range(n):
                A[i][r] += A[i][s]
            piv = r
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            for row in A:
                row[k], row[piv] = row[piv], row[k]
        d = A[k][k]
        if d > 0:
            pos += 1
        else:
            neg += 1
        for i in range(k + 1, n):
            if A[i][k] != 0:
                f = A[i][k] / d
                for j in range(k, n):
                    A[i][j] -= f * A[k][j]
                for j2 in range(k, n):
                    A[j2][i] = A[i][j2]
    return pos, neg, n - pos - neg


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B)))
             for j in range(len(B[0]))] for i in range(len(A))]


def transpose(A):
    return [list(col) for col in zip(*A)]


# --- 2-torsion points and incidence -------------------------------------
# E_i[2] = {0, 1/2, i/2, (1+i)/2}; coordinates (a, b) for (a + bi)/2 over F2.
# Multiplication by i: (a, b) -> (-b, a) = (b, a) over F2.
points = [((x1, x2), (y1, y2))
          for (x1, x2, y1, y2) in product(range(2), repeat=4)]


def on_curve(p, j):
    x, y = p
    if j == 0:
        return y == (0, 0)          # F1 = E_i x {0}
    if j == 1:
        return x == (0, 0)          # F2 = {0} x E_i
    if j == 2:
        return y == x               # diagonal
    return y == (x[1], x[0])        # graph of [i]


B = [[1 if on_curve(p, j) else 0 for j in range(4)] for p in points]
BtB = matmul(transpose(B), B)

print("2-torsion points:", len(points))
print("incidence column sums |S_j|:", [sum(B[i][j] for i in range(16))
                                      for j in range(4)])
print("B^T B (common 2-torsion counts |S_i cap S_j|):")
for row in BtB:
    print("   ", row)

# --- NS(A) Gram for (F1, F2, D, G) ---------------------------------------
G_A = [[0, 1, 1, 1],
       [1, 0, 1, 1],
       [1, 1, 0, 2],
       [1, 1, 2, 0]]
det_GA = det_bareiss(G_A)
print("\nNS(A) Gram (F1,F2,D,G) determinant:", det_GA)
print("NS(A) Gram signature:", signature(G_A),
      "(expect (1,3): one positive, three negative)")

# --- Produced 20x20 Gram --------------------------------------------------
# C-block from (G_A - B^T B)/2; assert integrality.
C_block = []
for i in range(4):
    row = []
    for j in range(4):
        num = G_A[i][j] - BtB[i][j]
        assert num % 2 == 0, (i, j, num)
        row.append(num // 2)
    C_block.append(row)
print("\nC-block (C_i . C_j) = (G_A - B^T B)/2:")
for row in C_block:
    print("   ", row)

Gram = [[0] * 20 for _ in range(20)]
for i in range(16):
    Gram[i][i] = -2
    for j in range(4):
        Gram[i][16 + j] = B[i][j]
        Gram[16 + j][i] = B[i][j]
for i in range(4):
    for j in range(4):
        Gram[16 + i][16 + j] = C_block[i][j]

det_prod = det_bareiss(Gram)
sig = signature(Gram)
print("\nproduced Gram: 20x20, all diagonal entries",
      sorted({Gram[i][i] for i in range(20)}))
print("det(Gram_produced) =", det_prod)
print("signature =", sig, "(expect (1, 19, 0))")

# --- Saturation ratio ------------------------------------------------------
disc_NS_X = -16  # derived/literature: see README; sign from signature
ratio = Fraction(det_prod, disc_NS_X)
print("\ndisc NS(X) =", disc_NS_X, " (|disc| = disc T_X = det diag(4,4) = 16)")
print("ratio det_produced / disc NS(X) =", ratio)
assert ratio.denominator == 1 and ratio > 0
m = isqrt(ratio.numerator)
assert m * m == ratio.numerator, "ratio is not a perfect square!"
print("ratio =", m, "^2  =>  index m =", m)
print("\nConclusion: the 20 produced (-2)-curves generate a sublattice of")
print("index", m, "in NS(X); saturation is NOT achieved by this set alone.")
print("Missing classes are divisibility/glue classes (Kummer even-set")
print("half-sums and pullback halves); adding them is step 2.")
