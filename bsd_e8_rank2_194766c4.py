#!/usr/bin/env python3
"""E8: rank-2 joint falsifier on 194766c4 (analytic |Sha| = 4), second curve.

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.

Candidate pinned firsthand on the LMFDB curve page itself,
https://www.lmfdb.org/EllipticCurve/Q/194766c4/ (Cremona label
194766c4, LMFDB label 194766.bg1), read 2026-12-05:

  Minimal model E: y^2 + x y = x^3 - 2077504 x - 1152726172
  ([1, 0, 0, -2077504, -1152726172]), conductor N = 194766
  = 2 * 3 * 11 * 13 * 227, minimal discriminant Delta = 389532
  = 2^2 * 3 * 11 * 13 * 227 > 0 (semistable, two real components).
  Short model (page's minimize line): y^2 = x^3 - 2692445211 x
  - 53773514945226, via X = 36 x + 3, Y = 216 y + 108 x.
  Analytic rank 2, Mordell-Weil rank 2, MW group Z^2 x Z/2.
  Generators (short model) P1 = (197571, 84417552),
  hhat = 8.4049404510600571258755768585;
  P2 = (555267, 411888240), hhat = 9.3496591381469759665654150018;
  torsion generator (-29958, 0), order 2.
  Tamagawa product 2: c_2 = 2 (I_2 split), c_3 = 1 (I_1 split),
  c_11 = 1 (I_1 nonsplit), c_13 = 1 (I_1 split),
  c_227 = 1 (I_1 nonsplit) -- all multiplicative.
  Analytic order of Sha = 4 (rounded); L^(2)(E,1)/2! =
  18.367150247398380628561590604, Omega_E =
  0.12575176415438964357443294755, Reg = 73.029393944916814150362428941
  (tabulated cross-checks only).

Search path, for the record: the Phase 6 literature lead (Delaunay
finite-size table of the 21 rank-2 analytic-|Sha| = 4 cases) names
194766c4 at conductor 194766; every invariant above was then
verified on the LMFDB page, not taken from the lead.

BSD predicts, at rank 2,
  L''(E,1)/2 = Omega_E * Reg_E * |Sha| * prod c_p / |tors|^2,
with Reg_E the determinant of the 2x2 Neron-Tate Gram matrix of a
saturated basis. So Q = [L''(E,1)/2] * |tors|^2 / (Omega_E * Reg *
prod c_p) must land at the tabulated analytic |Sha| = 4. A lattice
index k in the basis would move Q to 4k^2 or 4/k^2 (16 or 1 for
k = 2); a wrong off-diagonal pairing moves Reg and hence Q off 4 by
a non-square factor. This is the second independent curve at the
joint stress point (Phase 6 ran 194040co6): Q = 4 here separates
pipeline soundness from a one-off coincidence.

Computed here: a_n by the corrected machinery of bsd_e4_sha_571a1.py
on the minimal model (brute-force cross-checks p <= 23 and p = 227,
covering every bad prime); all five Tamagawa numbers from
ord_p(Delta_min) and a_p (all multiplicative, so no tabulated
Tamagawa input); L''(E,1)/2 by the incomplete-gamma Lambda series
(bsd_e3) with numerical second differentiation at s = 1, w = +1
(local root numbers -1,-1,+1,-1,+1 at 2,3,11,13,227 times w_inf
= -1 give w = +1); Omega_E by the real period integral on the
short model with the short-model differential dx/(2y): the Neron
differential is omega = dx/(2y + x) = 6 * dX/(2Y) under
X = 36x + 3, Y = 216y + 108x, so Omega_E = 6 * (oval + identity)
with the pieces int dx/y on the short model, cross-checked against
the minimal-model integral int dx/sqrt(g(x)),
g(x) = x^3 + x^2/4 - 2077504 x - 1152726172; canonical heights
hhat(P1), hhat(P2), hhat(P1+P2) by exact Fraction doubling with gcd
reduction on the short model, pairing by polarization, Reg = Gram
determinant, with Silverman-scale truncation errors propagated to
Q. 7 doublings, as in E7: the truncation error stays orders of
magnitude below the gap between 4 and the nearest saturation
alternatives (16 and 1).
Assumptions, explicit: rank 2, generator saturation, torsion order
2, and analytic |Sha| = 4 as target are tabulated inputs (LMFDB).
The Tamagawa numbers, L''(E,1)/2, Omega_E, and the Gram matrix are
computed here; tabulated values are cross-checks only. Q = 4 is
consistency with the tabulated saturation and Sha jointly, not a
proof of either: an unsaturated basis with index k and
|Sha| = 4/k^2 would produce the same Q, and only the tabulated
saturation rules that out.
"""
import math
from fractions import Fraction

import mpmath as mp

from bsd_e1_special_values import disc_c4
from bsd_e4_sha_571a1 import a_n_table_fixed, a_p_bruteforce

mp.mp.dps = 50

A_MIN = (1, 0, 0, -2077504, -1152726172)
A = (0, 0, 0, -2692445211, -53773514945226)  # short model
N = 194766
W = +1
P1 = (Fraction(197571), Fraction(84417552))
P2 = (Fraction(555267), Fraction(411888240))
TORS = 2
BAD = (2, 3, 11, 13, 227)
TAMAGAWA_TABULATED = {2: 2, 3: 1, 11: 1, 13: 1, 227: 1}
STEPS = 7


def ord_p(n, p):
    n = abs(n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def on_curve(Pt):
    x, y = Pt
    return y * y == x ** 3 + A[3] * x + A[4]


def add(Pt, Qt):
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2 and y1 == -y2:
        return None
    if Pt == Qt:
        lam = (3 * x1 * x1 + A[3]) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    return (x3, lam * (x1 - x3) - y1)


def canonical_height(Pt, steps=STEPS):
    """Exact Fraction doubling; h_n = log H(x(2^n P))/4^n.
    Truncation scale C/4^n, C = (1/12) log|Delta| + log 2."""
    hs = []
    Q = Pt
    for n in range(steps + 1):
        x = Q[0]
        hs.append(math.log(max(abs(x.numerator), x.denominator)) / (4 ** n))
        Q = add(Q, Q)
    disc, _ = disc_c4(A)
    trunc = (math.log(abs(disc)) / 12 + math.log(2)) / (4 ** steps)
    return hs, hs[-1], trunc


def L_value(an, s):
    """L(E,s) via Lambda(s) = sum_n a_n [G(s,n) + w G(2-s,n)],
    G(s,n) = (2 pi n/sqrt(N))^{-s} Gamma(s, 2 pi n/sqrt(N))."""
    total = mp.mpf(0)
    sqN = mp.sqrt(N)
    for n in range(1, len(an)):
        if an[n] == 0:
            continue
        x = 2 * mp.pi * n / sqN
        g1 = x ** (-s) * mp.gammainc(s, x, mp.inf)
        g2 = x ** (s - 2) * mp.gammainc(2 - s, x, mp.inf)
        total += an[n] * (g1 + W * g2)
    return total * N ** (-s / 2) * (2 * mp.pi) ** s / mp.gamma(s)


def _piece(lo, hi, roots):
    # int_lo^hi dx/sqrt(F(x)), F factored over roots e1<e2<e3, with
    # endpoint singularities removed (E7 shape): x = lo + t^2 on the
    # first unit, x = hi - t^2 on the last unit (if hi finite), plain
    # quadrature between; a single sin^2 substitution on narrow
    # intervals (here e2 - e1 ~ 0.006), where unit-length endpoint
    # pieces would overlap and double-count.
    e1, e2, e3 = roots
    F = lambda x: (x - e1) * (x - e2) * (x - e3)
    if hi != mp.inf and hi - lo < 2:
        w = hi - lo
        other = [e for e in roots if e != lo and e != hi][0]
        return mp.re(mp.quad(
            lambda th: 2 / mp.sqrt(abs(lo + w * mp.sin(th) ** 2 - other)),
            [0, mp.pi / 2]))
    others_lo = [e for e in roots if e != lo]
    total = mp.mpf(0)
    total += mp.quad(
        lambda t: 2 / mp.sqrt(abs((lo + t * t - others_lo[0])
                                  * (lo + t * t - others_lo[1]))), [0, 1])
    if hi == mp.inf:
        total += mp.quad(lambda x: 1 / mp.sqrt(F(x)), [lo + 1, mp.inf])
    else:
        others_hi = [e for e in roots if e != hi]
        total += mp.quad(lambda x: 1 / mp.sqrt(F(x)), [lo + 1, hi - 1])
        total += mp.quad(
            lambda t: 2 / mp.sqrt(abs((hi - t * t - others_hi[0])
                                      * (hi - t * t - others_hi[1]))), [0, 1])
    return mp.re(total)


def real_period():
    # Short model y^2 = F(x) = x^3 - 2692445211 x - 53773514945226;
    # disc > 0, three real roots e1 < e2 < e3; F >= 0 on [e1, e2]
    # and [e3, inf). Exact root x = -29958 (order-2 torsion point);
    # divide it out rather than trusting polyroots (E7 lesson).
    a3, a4 = A[3], A[4]
    r = -29958
    assert r ** 3 + a3 * r + a4 == 0
    # x^3 + a3 x + a4 = (x - r)(x^2 + r x + (a3 + r^2))
    b, c = mp.mpf(r), mp.mpf(a3 + r * r)
    discr = b * b - 4 * c
    assert discr > 0
    e2 = (-b - mp.sqrt(discr)) / 2
    e3 = (-b + mp.sqrt(discr)) / 2
    roots = sorted([mp.mpf(r), e2, e3])
    e1, e2, e3 = roots
    oval = _piece(e1, e2, roots)
    ident = _piece(e3, mp.inf, roots)
    # Short-model differential dx/(2y); each real component traverses
    # its interval twice, so int over a component = the dx/y
    # integral over its interval. The Neron differential of the
    # minimal model is omega = dx/(2y+x) = 6 dX/(2Y) under
    # X = 36x+3, Y = 216y+108x, hence Omega_E = 6*(oval + ident).
    omega = 6 * (oval + ident)
    # Cross-check on the minimal model: (y + x/2)^2 = g(x) =
    # x^3 + x^2/4 - 2077504 x - 1152726172, omega = dx/(2 sqrt(g)),
    # roots x = (X-3)/36; Omega_E = sum of int dx/sqrt(g) pieces.
    groots = sorted([(X - 3) / 36 for X in roots])
    g1, g2, g3 = groots
    g = lambda x: (x - g1) * (x - g2) * (x - g3)
    goval = _piece(g1, g2, groots)
    gident = _piece(g3, mp.inf, groots)
    omega_min = goval + gident
    return omega, oval, ident, roots, omega_min


def main():
    print("E8 rank-2 joint falsifier on 194766c4 -- NUMERICAL only")
    print("BSD is OPEN; this checks machinery + saturation vs tabulated Sha.\n")
    print("Candidate pinned firsthand: LMFDB 194766.bg1 (Cremona 194766c4),")
    print("analytic Sha = 4 (rounded) on the curve page itself.\n")

    P12 = add(P1, P2)
    print(f"P1 on E: {on_curve(P1)}, P2 on E: {on_curve(P2)}, P1+P2 on E: {on_curve(P12)}")
    print(f"torsion (-29958, 0) on E: {on_curve((Fraction(-29958), Fraction(0)))}")

    disc_min, _ = disc_c4(A_MIN)
    disc_short, _ = disc_c4(A)
    print(f"minimal discriminant = {disc_min}, short-model discriminant = {disc_short}")
    an, ap = a_n_table_fixed(A_MIN, 8000)
    print("a_p (p<=23):", {p: ap[p] for p in sorted(ap) if p <= 23})
    print("a_p brute-force cross-check (p<=23 and p=227):",
          all(ap[p] == a_p_bruteforce(A_MIN, p)
              for p in sorted(ap) if p <= 23 or p == 227))
    print("bad-prime a_p:", {p: ap[p] for p in BAD},
          "(split 2,3,13 -> +1; nonsplit 11,227 -> -1)")

    tam = {}
    for p in BAD:
        n = ord_p(disc_min, p)
        c = n if ap[p] == 1 else (1 if n % 2 == 1 else 2)
        tam[p] = c
        print(f"p={p}: ord_p(Delta)={n}, a_p={ap[p]}, c_p computed={c}, tabulated={TAMAGAWA_TABULATED[p]}")
        assert c == TAMAGAWA_TABULATED[p]
    prod_c = math.prod(tam.values())
    print(f"prod c_p = {prod_c} (all five computed; semistable, no tabulated Tamagawa input)")

    L1 = L_value(an, mp.mpf(1))
    Lp1 = mp.diff(lambda s: L_value(an, s), mp.mpf(1), n=1)
    Lpp = mp.diff(lambda s: L_value(an, s), mp.mpf(1), n=2)
    print(f"\nL(E,1)   = {mp.nstr(L1, 8)}  (expect 0, analytic rank 2)")
    print(f"L'(E,1)  = {mp.nstr(Lp1, 8)}  (expect 0)")
    print(f"L''(E,1)/2 = {mp.nstr(Lpp / 2, 15)}")
    print("tabulated L^(2)(E,1)/2! = 18.367150247398380628561590604 (LMFDB, cross-check only)")

    omega, oval, ident, roots, omega_min = real_period()
    print(f"\nreal roots e1,e2,e3 = {[mp.nstr(r, 12) for r in roots]}")
    print(f"oval piece int_e1^e2 dx/y = {mp.nstr(oval, 15)}")
    print(f"identity piece int_e3^inf dx/y = {mp.nstr(ident, 15)}")
    print(f"Omega_E = 6*(oval+ident) = {mp.nstr(omega, 15)}")
    print(f"Omega_E minimal-model cross-check = {mp.nstr(omega_min, 15)}")
    print("tabulated Omega_E = 0.12575176415438964357443294755 (LMFDB, cross-check only)")

    hs1, h11, trunc = canonical_height(P1)
    hs2, h22, _ = canonical_height(P2)
    hs12, h12sum, _ = canonical_height(P12)
    h12 = (h12sum - h11 - h22) / 2
    reg = h11 * h22 - h12 * h12
    # Error propagation: each height +- trunc; pairing +- 3*trunc/2.
    dreg = h22 * trunc + h11 * trunc + 2 * abs(h12) * (1.5 * trunc)
    print("\ndoubling heights h_n = log H(x(2^n P))/4^n:")
    for i in range(STEPS + 1):
        print(f"  n={i}: P1 {hs1[i]:.12f}  P2 {hs2[i]:.12f}  P1+P2 {hs12[i]:.12f}")
    print(f"Gram matrix: [[{h11:.12f}, {h12:.12f}], [{h12:.12f}, {h22:.12f}]]")
    print(f"height truncation scale per height ~ {trunc:.2e}")
    print(f"Reg_E = det Gram = {reg:.12f} +- {dreg:.2e}")
    print("tabulated Reg = 73.029393944916814150362428941 (LMFDB, cross-check only)")
    print("tabulated hhat(P1) = 8.4049404510600571258755768585, hhat(P2) = 9.3496591381469759665654150018")

    Q = (Lpp / 2) * TORS ** 2 / (omega * mp.mpf(reg) * prod_c)
    rel = dreg / reg
    print(f"\nQ = [L''(E,1)/2]*|tors|^2/(Omega_E*Reg*prod c_p) = {mp.nstr(Q, 15)}")
    print(f"height-truncation relative error ~ {rel:.2e} -> Q uncertainty ~ {float(Q)*rel:.2e}")
    print("Q = 4 iff BSD identity holds with |Sha| = 4 and the basis saturated;")
    print("Q = 16 or 1 would expose lattice index 2; off 4 by a non-square")
    print("factor would expose an off-diagonal pairing error.")


if __name__ == "__main__":
    main()
