#!/usr/bin/env python3
"""Second K3 saturation calibration: X = Kum(E x E), E CM by Z[sqrt(-2)].

Exact integer/rational arithmetic only.  Filed 2026-12-16, batch 6.

Produced set (20 classes): 16 exceptional e_p over A[2], A = E x E, plus
strict transforms C1..C4 of F1=E x {0}, F2={0} x E, D=diagonal, and
G=graph of a=[sqrt(-2)].

Inputs derived in README.md:
  On A (K_A=0, all four elliptic, self-intersection 0):
    F1.F2 = F1.D = F2.D = F2.G = 1,
    F1.G = deg(a) = Norm(a) = 2,
    D.G  = deg(1-a) = Norm(1-a) = 3.
  a acts on E[2] as a nonzero nilpotent (a^2=-2; a cannot kill E[2],
  else Norm(a) divisible by 4), conjugate over F2 to (x1,x2)->(0,x1).
  Quotient formula: e_p.C_j = incidence; 2(C_i.C_j)=D_i.D_j-|S_i cap S_j|.

Target disc NS(X) = -32 (README: NS(A) Gram det -8 and saturation forced
by evenness, T_A=diag(2,4), T_X=T_A(2)=diag(4,8) [literature], sign from
signature (1,19)).

Also adjoins two even-eight glue half-sums to show production still
incomplete (index 32 -> 16 -> 8), unlike the closed E_i calibration.
"""
from fractions import Fraction
from itertools import product
from math import isqrt


def det_fraction(M):
    A = [[Fraction(x) for x in row] for row in M]
    n = len(A)
    det = Fraction(1)
    for k in range(n):
        piv = next((r for r in range(k, n) if A[r][k] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            det = -det
        det *= A[k][k]
        for i in range(k + 1, n):
            f = A[i][k] / A[k][k]
            for j in range(k, n):
                A[i][j] -= f * A[k][j]
    return det


def signature(M):
    A = [[Fraction(x) for x in row] for row in M]
    n = len(A); pos = neg = 0
    for k in range(n):
        piv = next((r for r in range(k, n) if A[r][r] != 0), None)
        if piv is None:
            pair = next(((r, s) for r in range(k, n) for s in range(k, n)
                         if r != s and A[r][s] != 0), None)
            if pair is None:
                break
            r, s = pair
            for j in range(n): A[r][j] += A[s][j]
            for i in range(n): A[i][r] += A[i][s]
            piv = r
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            for row in A: row[k], row[piv] = row[piv], row[k]
        d = A[k][k]
        pos += d > 0; neg += d < 0
        for i in range(k + 1, n):
            if A[i][k] != 0:
                f = A[i][k] / d
                for j in range(k, n): A[i][j] -= f * A[k][j]
                for j2 in range(k, n): A[j2][i] = A[i][j2]
    return pos, neg, n - pos - neg


def gram_of(basis, G):
    """Gram matrix of rational coordinate vectors basis under form G."""
    n = len(G)
    return [[sum(basis[i][r] * G[r][s] * basis[j][s]
                 for r in range(n) for s in range(n))
             for j in range(len(basis))] for i in range(len(basis))]


# A[2] coordinates p=(x1,x2,y1,y2); a(x1,x2) = (0,x1) over F2.
points = list(product(range(2), repeat=4))

def on_curve(p, j):
    x, y = p[:2], p[2:]
    return [y == (0, 0), x == (0, 0), y == x, y == (0, x[0])][j]

B = [[int(on_curve(p, j)) for j in range(4)] for p in points]
BtB = [[sum(B[i][a] * B[i][b] for i in range(16)) for b in range(4)]
       for a in range(4)]
print("2-torsion points:", len(points))
print("incidence column sums |S_j|:", [sum(r[j] for r in B) for j in range(4)])
print("B^T B (common 2-torsion counts):")
for row in BtB: print("   ", row)

G_A = [[0, 1, 1, 2],
       [1, 0, 1, 1],
       [1, 1, 0, 3],
       [2, 1, 3, 0]]
print("\nNS(A) Gram (F1,F2,D,G) determinant:", det_fraction(G_A))
print("NS(A) Gram signature:", signature(G_A), "(expect (1,3))")

C_block = []
for i in range(4):
    row = []
    for j in range(4):
        num = G_A[i][j] - BtB[i][j]
        assert num % 2 == 0, (i, j, num)
        row.append(num // 2)
    C_block.append(row)
print("\nC-block (C_i.C_j) = (G_A - B^T B)/2:")
for row in C_block: print("   ", row)
print("note C_D.C_G = 1: diagonal and graph strict transforms meet,")
print("unlike the E_i calibration where all four were disjoint.")

Gram = [[0] * 20 for _ in range(20)]
for i in range(16):
    Gram[i][i] = -2
    for j in range(4):
        Gram[i][16 + j] = Gram[16 + j][i] = B[i][j]
for i in range(4):
    for j in range(4):
        Gram[16 + i][16 + j] = C_block[i][j]

det_prod = det_fraction(Gram)
print("\nproduced Gram: 20x20, diagonal entries",
      sorted({Gram[i][i] for i in range(20)}))
print("det(Gram_produced) =", det_prod)
print("signature =", signature(Gram), "(expect (1,19,0))")

disc_NS_X = -32
ratio = Fraction(det_prod, disc_NS_X)
m = isqrt(ratio.numerator)
assert ratio.denominator == 1 and m * m == ratio.numerator
print("\ndisc NS(X) =", disc_NS_X,
      " (|disc| = det T_X = det diag(4,8) = 32)")
print("ratio det_produced / disc NS(X) =", ratio, "=", m, "^2")
print("=> produced sublattice index m =", m, "in NS(X): INCOMPLETE.")

# Partial glue: adjoin two even-eight half-sums g_M=(1/2)sum_{p in M} e_p,
# M = {y2=0}, then {y2=1} (in NS(X) by the translate argument, README).
# Coordinates in the produced Q-basis; replace a pivot basis vector whose
# coefficient is +-1/2, so each step adjoins exactly that glue class.
basis = [[Fraction(int(i == j)) for j in range(20)] for i in range(20)]
print("\npartial glue adjunction (production remains incomplete):")
for name, coord in [("g[y2=0]", 3), ("g[y2=1]", 3)]:
    val = 0 if name.endswith("0]") else 1
    g = [Fraction(0)] * 20
    for i, p in enumerate(points):
        if p[coord] == val:
            g[i] = Fraction(1, 2)
    # express g in current basis: solve via Gram-free coordinate tracking.
    # Current basis vectors are stored in original coordinates; find pivot
    # original coordinate where g has +-1/2 and basis vector is e_pivot
    # possibly already replaced -- instead track transformation directly:
    # choose first index r with g[r] = 1/2 and basis[r] = unit vector.
    r = next(i for i in range(20)
             if g[i] == Fraction(1, 2)
             and basis[i] == [Fraction(int(i == j)) for j in range(20)])
    basis[r] = g
    det_now = det_fraction(gram_of(basis, Gram))
    ratio_now = Fraction(det_now, disc_NS_X)
    m_now = isqrt(ratio_now.numerator)
    assert ratio_now.denominator == 1 and m_now * m_now == ratio_now.numerator
    print(f"  adjoin {name}: det Gram = {det_now}, ratio = {ratio_now}"
          f" = {m_now}^2, index m = {m_now}")
print("\nConclusion: second calibration, disc -32 (not -16), produced")
print("index 32, and after two glue classes still index 8: the audit")
print("quantifies incomplete production at every stage. Saturation")
print("would need three more independent order-2 glue classes.")
