#!/usr/bin/env python3
"""
BSD saturation audit for E = 389a1 (rank 2), local numerical scratch.

Curve: y^2 + y = x^3 + x^2 - 2x,  a-invariants [0,1,1,-2,0].
Generators (LMFDB/Cremona): P=(0,0), Q=(1,0).

Canonical (Neron-Tate) heights are computed INDEPENDENTLY here by Tate's
limit  hhat(R) = lim_{n->inf} h(2^n R)/4^n,  h = log max(|num x|, den x),
with exact rational point doubling (fractions.Fraction).  Pairing by
polarization: <P,Q> = (hhat(P+Q)-hhat(P)-hhat(Q))/2.

Then the saturation audit: for produced points spanning a sublattice W of
index m in the full Mordell-Weil lattice V (basis matrix A, |det A|=m),
    det Gram(W) = m^2 det Gram(V) = m^2 Reg.
Comparing det Gram(W) against the BSD-predicted regulator
    Reg_pred(Sha=1) = (L''(E,1)/2!) * |E(Q)_tors|^2 / (Omega * prod c_p)
gives ratio = m^2 / |Sha|  (under BSD), so sqrt(ratio) audits saturation
and Sha jointly.  LMFDB values used only for L'', Omega, Tamagawa,
torsion, and as cross-checks of heights/regulator.

Sources: LMFDB 389.a1 https://www.lmfdb.org/EllipticCurve/Q/389/a/1
(accessed 2026-12-15): rank 2, gens (0,0),(1,0), heights
0.32700077365160495, 0.47671165934373954, regulator
0.15246017794314375, Omega 4.98042512171011, prod c_p = 1,
torsion trivial, L''(E,1)/2! = 0.75931650028842677, analytic Sha = 1.
"""
from fractions import Fraction
import math

# --- exact arithmetic on E: y^2 + y = x^3 + x^2 - 2x -----------------------
# General form y^2 + a1 xy + a3 y = x^3 + a2 x^2 + a4 x + a6
a1, a2, a3, a4, a6 = 0, 1, 1, -2, 0
O = None  # point at infinity

def neg(P):
    if P is O: return O
    x, y = P
    return (x, -y - a1 * x - a3)

def add(P, Q):
    if P is O: return Q
    if Q is O: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and y1 + y2 + a1 * x1 + a3 == 0:
        return O
    if P == Q:
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / (2 * y1 + a1 * x1 + a3)
        nu = (-x1**3 + a4 * x1 + 2 * a6 - a3 * y1) / (2 * y1 + a1 * x1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
        nu = (y1 * x2 - y2 * x1) / (x2 - x1)
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    y3 = -(lam + a1) * x3 - nu - a3
    return (x3, y3)

def mul(n, P):
    R = O
    while n:
        if n & 1: R = add(R, P)
        P = add(P, P); n >>= 1
    return R

def on_curve(P):
    if P is O: return True
    x, y = P
    return y*y + a1*x*y + a3*y == x**3 + a2*x*x + a4*x + a6

def naive_height(P):
    if P is O: return 0.0
    x = P[0]
    return math.log(max(abs(x.numerator), x.denominator))

def canonical_height(P, nmax=7):
    """Tate limit; returns (estimate, table of successive estimates)."""
    table = []
    R = P
    for n in range(nmax + 1):
        table.append(naive_height(R) / 4**n)
        R = add(R, R)
    return table[-1], table

# --- data -------------------------------------------------------------------
P = (Fraction(0), Fraction(0))
Q = (Fraction(1), Fraction(0))
assert on_curve(P) and on_curve(Q)
PQ = add(P, Q)
print("E = 389a1: y^2 + y = x^3 + x^2 - 2x,  P=(0,0), Q=(1,0)")
print(f"P+Q = ({PQ[0]}, {PQ[1]}), on curve: {on_curve(PQ)}")
print()
print("Tate-limit canonical heights h(2^n R)/4^n:")
heights = {}
for name, R in [("P", P), ("Q", Q), ("P+Q", PQ)]:
    est, table = canonical_height(R)
    heights[name] = est
    print(f"  {name:4s} " + "  ".join(f"{v:.12f}" for v in table))
    print(f"       successive diffs: " +
          "  ".join(f"{abs(table[i+1]-table[i]):.2e}" for i in range(len(table)-1)))

hP, hQ, hPQ = heights["P"], heights["Q"], heights["P+Q"]
pair = (hPQ - hP - hQ) / 2
G = [[hP, pair], [pair, hQ]]
detG = hP * hQ - pair * pair
print()
print(f"Height Gram matrix G = [[{hP:.15f}, {pair:.15f}],")
print(f"                        [{pair:.15f}, {hQ:.15f}]]")
print(f"det G (computed regulator) = {detG:.15f}")

# LMFDB cross-checks
lmfdb = dict(hP=0.32700077365160495, hQ=0.47671165934373954,
             reg=0.15246017794314375, omega=4.98042512171011,
             Lstar=0.75931650028842677, tam=1, tors=1)
print(f"LMFDB heights:  hP={lmfdb['hP']:.15f} (diff {hP-lmfdb['hP']:+.2e})")
print(f"                hQ={lmfdb['hQ']:.15f} (diff {hQ-lmfdb['hQ']:+.2e})")
print(f"LMFDB regulator = {lmfdb['reg']:.15f} (diff {detG-lmfdb['reg']:+.2e})")

# BSD-predicted regulator (assuming |Sha|=1)
reg_pred = lmfdb['Lstar'] * lmfdb['tors']**2 / (lmfdb['omega'] * lmfdb['tam'])
print()
print(f"BSD prediction Reg_pred(Sha=1) = L*/(Omega*prod c) = {reg_pred:.15f}")
print(f"ratio detG/Reg_pred = {detG/reg_pred:.12f}   (= 1/|Sha| under BSD if saturated)")

# --- saturation audit -------------------------------------------------------
def gram_det_of_points(R1, R2):
    """det of height Gram of two produced points, via Tate heights."""
    h1, _ = canonical_height(R1)
    h2, _ = canonical_height(R2)
    h12, _ = canonical_height(add(R1, R2))
    pr = (h12 - h1 - h2) / 2
    return h1 * h2 - pr * pr

def combo(u, v):  # u*P + v*Q
    return add(mul(u, P) if u >= 0 else neg(mul(-u, P)),
               mul(v, Q) if v >= 0 else neg(mul(-v, Q)))

print()
print("Saturation audit: produced pairs, index m=|det A|, det Gram(W) vs m^2*Reg")
print(f"{'produced':22s} {'m':>3s} {'detGram(W)':>18s} {'ratio to Reg':>14s} "
      f"{'sqrt ratio':>11s} {'ratio to Reg_pred':>18s}")
cases = [
    ("P, Q",            (1,0), (0,1)),
    ("P+Q, Q",          (1,1), (0,1)),
    ("P+Q, P-Q",        (1,1), (1,-1)),
    ("2P, Q",           (2,0), (0,1)),
    ("P, 2Q",           (1,0), (0,2)),
    ("3P, Q",           (3,0), (0,1)),
    ("2P+Q, P+2Q",      (2,1), (1,2)),
    ("2P, 2Q",          (2,0), (0,2)),
    ("3P, 3Q",          (3,0), (0,3)),
]
for label, u, v in cases:
    m = abs(u[0]*v[1] - u[1]*v[0])
    d = gram_det_of_points(combo(*u), combo(*v))
    print(f"{label:22s} {m:3d} {d:18.12f} {d/detG:14.9f} "
          f"{math.sqrt(d/detG):11.9f} {d/reg_pred:18.9f}")

print()
print("Reading: ratio to Reg is m^2 exactly (saturation lemma); ratio to")
print("Reg_pred = m^2/|Sha| under BSD.  Here sqrt(ratio to Reg_pred) recovers")
print("the index m, certifying P,Q saturated (m=1) given analytic Sha=1;")
print("a non-square ratio would falsify the accounting (wrong points,")
print("wrong Sha, or BSD itself).  Numerical evidence only: heights are")
print("Tate-limit approximations, L*/Omega are LMFDB values, rank/generators")
print("are taken from LMFDB/Cremona, not reproved.")
