#!/usr/bin/env python3
"""E10: rank-2 joint falsifier on 245310bs8 (analytic |Sha| = 4), fourth curve.

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.

Candidate pinned firsthand on the LMFDB curve page itself,
https://www.lmfdb.org/EllipticCurve/Q/245310bs8/ (Cremona label
245310bs8, LMFDB label 245310.bs1), read 2026-12-05:

  Minimal model E: y^2 + x y + y = x^3 + x^2 - 2143488860 x
  - 38197932575245 ([1, 1, 1, -2143488860, -38197932575245]),
  conductor N = 245310 = 2 * 3 * 5 * 13 * 17 * 37, minimal
  discriminant Delta = 744424937118785084494410
  = 2 * 3^32 * 5 * 13 * 17^4 * 37 > 0 (semistable, two real
  components).
  Short model (page's minimize line): y^2 = x^3 - 2777961562587 x
  - 1782121072807183626, via X = 36 x + 15, Y = 216 y + 108 x + 108
  (checked against the page's three generator coordinates).
  Analytic rank 2, Mordell-Weil rank 2, MW group Z^2 x Z/2.
  Generators (minimal model) P1 = (-962705/36, 2131405/216),
  hhat = 8.1528756000096812796898671360;
  P2 = (-47133749/1764, 718236905/74088),
  hhat = 14.877772111120391562714705881;
  torsion generator (-106989/4, 106985/8), order 2.
  Short-model generators P1 = (-962690, -756602),
  P2 = (-47133014/49, -271534780/343), torsion (-962886, 0).
  Tamagawa product 8: c_2 = 1 (I_1 split), c_3 = 2 (I_32 nonsplit),
  c_5 = 1 (I_1 split), c_13 = 1 (I_1 split), c_17 = 4 (I_4 split),
  c_37 = 1 (I_1 split) -- all multiplicative.
  Analytic order of Sha = 4 (rounded); L^(2)(E,1)/2! =
  19.098040384532205785489220757, Omega_E =
  0.022188056586533824297245062656, Reg = 107.59189470948875628595780545
  (tabulated cross-checks only).

Search path, for the record: this was the Phase 8 next target, named
by the same Delaunay finite-size lead table as Phases 6-8 (245310bs8
at conductor 245310, |Sha| = 4, Reg ~ 107.59, prod c_p = 8,
|tors| = 2); the label, model, generators, torsion, Tamagawa
product, and analytic Sha were verified on the LMFDB page itself,
not taken from the lead. (Web search did not index the curve page;
it was opened via the documented LMFDB label URL pattern and read
in full.)

BSD predicts, at rank 2,
  L''(E,1)/2 = Omega_E * Reg_E * |Sha| * prod c_p / |tors|^2,
with Reg_E the determinant of the 2x2 Neron-Tate Gram matrix of a
saturated basis. So Q = [L''(E,1)/2] * |tors|^2 / (Omega_E * Reg *
prod c_p) must land at the tabulated analytic |Sha| = 4. Phase 8
(226005g3) stressed prod c_p = 8 and |tors|^2 = 16 jointly; this
curve keeps prod c_p = 8 with the torsion denominator back at 4,
separating the local-factor stress from the torsion stress. A
lattice index k in the basis would move Q to 4k^2 or 4/k^2 (16 or
1 for k = 2); a wrong off-diagonal pairing moves Reg and hence Q
off 4 by a non-square factor.

Computed here: a_n by the corrected machinery of bsd_e4_sha_571a1.py
on the minimal model (brute-force cross-checks p <= 23 and p = 37,
covering every bad prime); all six Tamagawa numbers from
ord_p(Delta_min) and a_p (all multiplicative, so no tabulated
Tamagawa input); L''(E,1)/2 by the incomplete-gamma Lambda series
(bsd_e3) with a five-point stencil second derivative at s = 1
(h = 1/64 and 1/128, Richardson-extrapolated, spread printed, per
the Phase 8 pipeline lesson), w = +1 (local root numbers
-1,+1,-1,-1,-1,-1 at 2,3,5,13,17,37 times w_inf = -1 give w = +1);
Omega_E by the real period integral on the short model: Delta > 0,
three real roots with the exact root x = -962886 (order-2 torsion
x-coordinate) divided out rather than trusting polyroots (E7/E8
lesson), factored-form integrand with endpoint t^2 substitutions
and a sin^2 substitution on a narrow oval if needed. The Neron
differential is omega = dx/(2y + x + 1) = 6 * dX/(2Y) under
X = 36x + 15, Y = 216y + 108x + 108 (2Y = 216(2y + x + 1), dX = 36
dx), so Omega_E = 6 * (oval + identity), cross-checked against the
minimal-model integral of dx/sqrt(g(x)), g(x) = x^3 + x^2
- 2143488860 x - 38197932575245 + (x+1)^2/4; canonical heights
hhat(P1), hhat(P2), hhat(P1+P2) by exact Fraction doubling with gcd
reduction on the short model, pairing by polarization, Reg = Gram
determinant, with Silverman-scale truncation errors propagated to
Q. 7 doublings, as in E7/E8/E9. The torsion order is verified
exactly (2T = O, T != O), per the Phase 8 lesson.
Assumptions, explicit: rank 2, generator saturation, and analytic
|Sha| = 4 as target are tabulated inputs (LMFDB); the torsion
order 2 is verified exactly here. The Tamagawa numbers,
L''(E,1)/2, Omega_E, and the Gram matrix are computed here;
tabulated values are cross-checks only. Q = 4 is consistency with
the tabulated saturation and Sha jointly, not a proof of either:
an unsaturated basis with index k and |Sha| = 4/k^2 would produce
the same Q, and only the tabulated saturation rules that out.
"""
import math
from fractions import Fraction

import mpmath as mp

from bsd_e1_special_values import disc_c4
from bsd_e4_sha_571a1 import a_n_table_fixed, a_p_bruteforce

mp.mp.dps = 50

A_MIN = (1, 1, 1, -2143488860, -38197932575245)
A = (0, 0, 0, -2777961562587, -1782121072807183626)  # short model
N = 245310
W = +1
P1 = (Fraction(-962690), Fraction(-756602))
P2 = (Fraction(-47133014, 49), Fraction(-271534780, 343))
TORS_PT = (Fraction(-962886), Fraction(0))
TORS = 2
BAD = (2, 3, 5, 13, 17, 37)
TAMAGAWA_TABULATED = {2: 1, 3: 2, 5: 1, 13: 1, 17: 4, 37: 1}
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
    # endpoint singularities removed (E7/E8 shape): x = lo + t^2 on
    # the first unit, x = hi - t^2 on the last unit (if hi finite),
    # plain quadrature between; a single sin^2 substitution on narrow
    # intervals, where unit-length endpoint pieces would overlap and
    # double-count.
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
    # Short model y^2 = F(x) = x^3 - 2777961562587 x
    # - 1782121072807183626; disc > 0, three real roots e1 < e2 < e3;
    # F >= 0 on [e1, e2] and [e3, inf). Exact root x = -962886
    # (order-2 torsion point); divide it out rather than trusting
    # polyroots (E7/E8 lesson).
    a3, a4 = A[3], A[4]
    r = -962886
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
    # its interval twice, so int over a component = the dx/y integral
    # over its interval. The Neron differential of the minimal model
    # is omega = dx/(2y+x+1) = 6 dX/(2Y) under X = 36x+15,
    # Y = 216y+108x+108, hence Omega_E = 6*(oval + ident).
    omega = 6 * (oval + ident)
    # Cross-check on the minimal model: (y + (x+1)/2)^2 = g(x) =
    # x^3 + x^2 - 2143488860 x - 38197932575245 + (x+1)^2/4,
    # omega = dx/(2 sqrt(g)), roots x = (X-15)/36; Omega_E = sum of
    # int dx/sqrt(g) pieces.
    groots = sorted([(X - 15) / 36 for X in roots])
    g1, g2, g3 = groots
    goval = _piece(g1, g2, groots)
    gident = _piece(g3, mp.inf, groots)
    omega_min = goval + gident
    return omega, oval, ident, roots, omega_min


def main():
    print("E10 rank-2 joint falsifier on 245310bs8 -- NUMERICAL only")
    print("BSD is OPEN; this checks machinery + saturation vs tabulated Sha.\n")
    print("Candidate pinned firsthand: LMFDB 245310.bs1 (Cremona 245310bs8),")
    print("analytic Sha = 4 (rounded) on the curve page itself.\n")

    P12 = add(P1, P2)
    print(f"P1 on E: {on_curve(P1)}, P2 on E: {on_curve(P2)}, P1+P2 on E: {on_curve(P12)}")
    T2 = add(TORS_PT, TORS_PT)
    print(f"torsion point on E: {on_curve(TORS_PT)}, 2T = O: {T2 is None} "
          f"(order 2, |tors|^2 = 4)")

    disc_min, _ = disc_c4(A_MIN)
    disc_short, _ = disc_c4(A)
    print(f"minimal discriminant = {disc_min}, short-model discriminant = {disc_short}")
    an, ap = a_n_table_fixed(A_MIN, 8000)
    print("a_p (p<=23):", {p: ap[p] for p in sorted(ap) if p <= 23})
    print("a_p brute-force cross-check (p<=23 and p=37):",
          all(ap[p] == a_p_bruteforce(A_MIN, p)
              for p in sorted(ap) if p <= 23 or p == 37))
    print("bad-prime a_p:", {p: ap[p] for p in BAD},
          "(split 2,5,13,17,37 -> +1; nonsplit 3 -> -1)")

    tam = {}
    for p in BAD:
        n = ord_p(disc_min, p)
        c = n if ap[p] == 1 else (1 if n % 2 == 1 else 2)
        tam[p] = c
        print(f"p={p}: ord_p(Delta)={n}, a_p={ap[p]}, c_p computed={c}, tabulated={TAMAGAWA_TABULATED[p]}")
        assert c == TAMAGAWA_TABULATED[p]
    prod_c = math.prod(tam.values())
    print(f"prod c_p = {prod_c} (all six computed; semistable, no tabulated Tamagawa input)")

    # Five-point stencil derivatives of the Lambda series at s = 1
    # (Phase 8 lesson: mp.diff n=2 on this series is the bottleneck;
    # stencil error O(h^4), two h values, Richardson extrapolation,
    # spread printed as the numerical-error witness).
    def stencil(h):
        fm2, fm1, f0, fp1, fp2 = (L_value(an, 1 + k * h)
                                  for k in (-2, -1, 0, 1, 2))
        d1 = (-fp2 + 8 * fp1 - 8 * fm1 + fm2) / (12 * h)
        d2 = (-fp2 + 16 * fp1 - 30 * f0 + 16 * fm1 - fm2) / (12 * h * h)
        return f0, d1, d2 / 2

    L1, Lp1, lpp_coarse = stencil(mp.mpf(1) / 64)
    _, _, lpp_fine = stencil(mp.mpf(1) / 128)
    Lpp2 = lpp_fine + (lpp_fine - lpp_coarse) / 15
    print(f"\nL(E,1)   = {mp.nstr(L1, 8)}  (expect 0, analytic rank 2)")
    print(f"L'(E,1)  = {mp.nstr(Lp1, 8)}  (expect 0)")
    print(f"L''(E,1)/2 stencil h=1/64: {mp.nstr(lpp_coarse, 15)}")
    print(f"L''(E,1)/2 stencil h=1/128: {mp.nstr(lpp_fine, 15)}")
    print(f"L''(E,1)/2 Richardson: {mp.nstr(Lpp2, 15)} "
          f"(spread {mp.nstr(abs(lpp_fine - lpp_coarse), 3)})")
    print("tabulated L^(2)(E,1)/2! = 19.098040384532205785489220757 (LMFDB, cross-check only)")

    omega, oval, ident, roots, omega_min = real_period()
    print(f"\nroots e1,e2,e3 = {[mp.nstr(e, 15) for e in roots]} (oval width {mp.nstr(roots[1]-roots[0], 6)})")
    print(f"oval piece = {mp.nstr(oval, 15)}, identity piece = {mp.nstr(ident, 15)}")
    print(f"Omega_E = 6*(oval+ident) = {mp.nstr(omega, 15)}")
    print(f"Omega_E minimal-model cross-check = {mp.nstr(omega_min, 15)}")
    print("tabulated Omega_E = 0.022188056586533824297245062656 (LMFDB, cross-check only)")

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
    print("tabulated Reg = 107.59189470948875628595780545 (LMFDB, cross-check only)")
    print("tabulated hhat(P1) = 8.1528756000096812796898671360, hhat(P2) = 14.877772111120391562714705881")

    Q = Lpp2 * TORS ** 2 / (omega * mp.mpf(reg) * prod_c)
    rel = dreg / reg
    print(f"\nQ = [L''(E,1)/2]*|tors|^2/(Omega_E*Reg*prod c_p) = {mp.nstr(Q, 15)}")
    print(f"height-truncation relative error ~ {rel:.2e} -> Q uncertainty ~ {float(Q)*rel:.2e}")
    print("Q = 4 iff BSD identity holds with |Sha| = 4 and the basis saturated;")
    print("Q = 16 or 1 would expose lattice index 2; off 4 by a non-square")
    print("factor would expose an off-diagonal pairing error.")


if __name__ == "__main__":
    main()
