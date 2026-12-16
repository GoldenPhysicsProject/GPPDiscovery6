#!/usr/bin/env python3
"""K3 saturation step 2: adjoin glue classes, index 32 -> 1.

X = Kum(E_i x E_i) as in step 1 (k3_saturation.py / README.md).
Produced lattice L0: 16 exceptional e_p + strict transforms C_1..C_4,
Gram det -16384, index 32 in NS(X), disc NS(X) = -16.

Glue classes adjoined (all genuinely in NS(X), see README step 2):
for a coordinate hyperplane M in A[2] = F_2^4 (8 points), the half-sum
    g_M = (1/2) * sum_{p in M} e_p.
Each M used below is the union of the 2-torsion point sets of two
parallel translates of F1 = E_i x {0} or F2 = {0} x E_i by 2-torsion
points; summing the two strict-transform classes shows g_M in NS(X)
modulo L0 (in fact g_M = 2f - C_t - C_{t'} with 2f in L0).

Exact rational arithmetic only.  At each step we replace one basis
vector (pivot coefficient 1/2 in the glue vector's coordinates) by the
glue vector, recompute the 20x20 Gram matrix of the new basis from
coordinates, and its determinant; index = sqrt(det / disc NS(X)).
"""
from fractions import Fraction
from itertools import product
from math import isqrt

# --- step 1 data -----------------------------------------------------------
points = list(product(range(2), repeat=4))  # p = (x1, x2, y1, y2)


def on_curve(p, j):
    x, y = p[:2], p[2:]
    return [y == (0, 0), x == (0, 0), y == x, y == (x[1], x[0])][j]


B = [[1 if on_curve(p, j) else 0 for j in range(4)] for p in points]
G = [[0] * 20 for _ in range(20)]
for i in range(16):
    G[i][i] = -2
    for j in range(4):
        G[i][16 + j] = G[16 + j][i] = B[i][j]
for j in range(4):
    G[16 + j][16 + j] = -2
DISC = -16


def pair(u, v):
    return sum(u[i] * G[i][j] * v[j] for i in range(20) for j in range(20))


def det_fraction(M):
    """Exact determinant by fraction Gaussian elimination."""
    n = len(M)
    A = [row[:] for row in M]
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


def solve(basis, v):
    """Coordinates of v in row-basis `basis` (exact, 20x20)."""
    n = 20
    # Solve sum_i c_i basis[i] = v  <=>  basis^T c = v.
    A = [[basis[i][j] for i in range(n)] + [v[j]] for j in range(n)]
    for k in range(n):
        piv = next(r for r in range(k, n) if A[r][k] != 0)
        A[k], A[piv] = A[piv], A[k]
        d = A[k][k]
        A[k] = [x / d for x in A[k]]
        for i in range(n):
            if i != k and A[i][k] != 0:
                f = A[i][k]
                A[i] = [a - f * b for a, b in zip(A[i], A[k])]
    return [A[i][n] for i in range(n)]


# --- glue classes ----------------------------------------------------------
# (name, coordinate index, value, geometric description)
GLUE = [
    ("g[y2=0]", 3, 0, "F1 translates y=(0,0) and y=(1,0)"),
    ("g[y2=1]", 3, 1, "F1 translates y=(0,1) and y=(1,1)"),
    ("g[y1=0]", 2, 0, "F1 translates y=(0,0) and y=(0,1)"),
    ("g[x2=0]", 1, 0, "F2 translates x=(0,0) and x=(1,0)"),
    ("g[x1=0]", 0, 0, "F2 translates x=(0,0) and x=(0,1)"),
]

glue_vecs = []
for name, coord, val, desc in GLUE:
    M = [i for i, p in enumerate(points) if p[coord] == val]
    assert len(M) == 8
    v = [Fraction(1, 2) if i in M else Fraction(0) for i in range(20)]
    glue_vecs.append((name, desc, M, v))

print("Glue classes g_M = (1/2) sum_{p in M} e_p:")
for name, desc, M, v in glue_vecs:
    # integrality against produced basis and even norm
    pairings = [pair(v, [Fraction(int(i == k)) for i in range(20)])
                for k in range(20)]
    assert all(x.denominator == 1 for x in pairings), name
    assert pair(v, v) == -4, (name, pair(v, v))
    print(f"  {name}: |M|=8, norm {pair(v, v)}, pairings with e_p in "
          f"{{0,-1}}, with C_j {[str(pairings[16+j]) for j in range(4)]}"
          f"  [{desc}]")
print("pairwise glue pairings:")
for a in range(5):
    row = [str(pair(glue_vecs[a][3], glue_vecs[b][3])) for b in range(5)]
    assert all(Fraction(x).denominator == 1 for x in row)
    print("   ", row)

# --- adjoin one by one ------------------------------------------------------
basis = [[Fraction(int(i == k)) for i in range(20)] for k in range(20)]
labels = [f"e{points[i]}" for i in range(16)] + [f"C{j+1}" for j in range(4)]


def report(step, basis):
    gram = [[pair(basis[i], basis[j]) for j in range(20)] for i in range(20)]
    assert all(x.denominator == 1 for row in gram for x in row), "not integral"
    assert all(gram[i][i] % 2 == 0 for i in range(20)), "not even"
    det = det_fraction(gram)
    ratio = det / DISC
    assert ratio.denominator == 1 and ratio > 0
    m = isqrt(ratio.numerator)
    assert m * m == ratio.numerator
    print(f"step {step}: det Gram = {det}, ratio to disc NS(X) = {ratio}"
          f" = {m}^2, index m = {m}")
    return m


print("\nIndex progression:")
m = report(0, basis)
assert m == 32
for step, (name, desc, M, v) in enumerate(glue_vecs, start=1):
    coords = solve(basis, v)
    # pivot: a coordinate with denominator exactly 2 (glue not in lattice yet,
    # and 2v in lattice, so such a pivot exists iff adjoining halves index)
    piv = next((i for i, c in enumerate(coords) if c.denominator == 2), None)
    assert piv is not None, f"{name} already in generated lattice"
    assert all(c.denominator in (1, 2) for c in coords)
    print(f"adjoin {name} [{desc}]; pivot replaces basis vector "
          f"{labels[piv]} (coefficient {coords[piv]})")
    basis[piv] = v
    labels[piv] = name
    m = report(step, basis)

assert m == 1
print("\nFinal basis:", labels)
print("Generated lattice is integral, even, contained in NS(X) (all")
print("generators are divisor classes), det = -16 = disc NS(X),")
print("hence it equals NS(X): saturation achieved, index 32 -> 1.")
