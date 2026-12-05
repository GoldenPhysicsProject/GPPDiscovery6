"""E16: G2 defect candidates at rank 0 -- 571a1 vs 11a1 (NUMERICAL).

Computes the rank-0 quotient Q = L(E,1)*|tors|^2/(Omega_E * prod c_p)
for both curves, reusing E4's corrected a_n machinery and w=+1 series.
Q is the analytic order of Sha by definition; this grounds the
Phase 16 candidate check. It does not define a defect.
"""
import sys
sys.path.insert(0, "/home/hatch/workspace/gppdiscovery6-note")
import mpmath as mp
from fractions import Fraction
from bsd_e4_sha_571a1 import a_n_table_fixed, a_p_bruteforce, disc_c4, ord_p

mp.mp.dps = 40

CURVES = {
    "571a1": dict(a=(0, -1, 1, -929, -10595), N=571, tors=1),
    "11a1": dict(a=(0, -1, 1, -10, -20), N=11, tors=5),
}

def omega(a):
    a1, a2, a3, a4, a6 = a
    b2 = a1*a1 + 4*a2; b4 = 2*a4 + a1*a3; b6 = a3*a3 + 4*a6
    f = lambda x: 4*x**3 + b2*x*x + 2*b4*x + b6
    roots = []
    xs = [mp.mpf(i)/5 for i in range(-3000, 3001)]
    prev = f(xs[0])
    for i in range(1, len(xs)):
        v = f(xs[i])
        if prev == 0: roots.append(xs[i-1])
        elif v*prev < 0: roots.append(mp.findroot(f, (xs[i-1], xs[i])))
        prev = v
    roots = sorted(roots)
    print("  real roots of g:", [mp.nstr(r, 12) for r in roots])
    if len(roots) == 1:
        return 2 * mp.quad(lambda x: 1/mp.sqrt(f(x)), [roots[0], mp.inf])
    e1, e2, e3 = roots
    return 2 * (mp.quad(lambda x: 1/mp.sqrt(f(x)), [e1, e2])
            + mp.quad(lambda x: 1/mp.sqrt(f(x)), [e3, mp.inf]))

def add(P, Q, a):
    a1, a2, a3, a4, a6 = a
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2 + a1*x2 + a3) == 0: return None
    if P == Q:
        lam = (3*x1*x1 + 2*a2*x1 + a4 - a1*y1) / (2*y1 + a1*x1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    nu = y1 - lam*x1
    x3 = lam*lam + a1*lam - a2 - x1 - x2
    y3 = -(lam + a1)*x3 - nu - a3
    return (x3, y3)

for name, cfg in CURVES.items():
    a = cfg["a"]; N = cfg["N"]
    disc, c4 = disc_c4(a)
    print(f"== {name}  a={a} N={N} Delta={disc}")
    an, ap = a_n_table_fixed(a, 4000)
    print("  a_p brute-force cross-check (p<=23):",
          all(ap[p] == a_p_bruteforce(a, p) for p in sorted(ap) if p <= 23))
    prod_c = 1
    for p in sorted(ap):
        if N % p == 0:
            n = ord_p(disc, p)
            split = (ap[p] == 1)
            cp = n if split else (1 if n % 2 == 1 else 2)
            prod_c *= cp
            print(f"  bad p={p}: ord={n} a_p={ap[p]} split={split} c_p={cp}")
    c = 2 * mp.pi / mp.sqrt(N)
    L1 = 2 * sum(mp.mpf(an[n]) / n * mp.e ** (-c * n)
                 for n in range(1, len(an)) if an[n] != 0)
    Om = omega(a)
    tors = cfg["tors"]
    Q = L1 * tors**2 / (Om * prod_c)
    print(f"  L(E,1) = {mp.nstr(L1, 15)}")
    print(f"  Omega_E = {mp.nstr(Om, 15)}")
    print(f"  prod c_p = {prod_c}, |tors| = {tors} (tabulated)")
    print(f"  Q = {mp.nstr(Q, 15)}")

a = CURVES["11a1"]["a"]
P = (Fraction(5), Fraction(5))
R = None; out = []
for k in range(1, 7):
    R = add(R, P, a)
    out.append((k, None if R is None else (str(R[0]), str(R[1]))))
print("11a1 multiples of (5,5):", out)
