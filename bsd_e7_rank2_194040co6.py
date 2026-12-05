#!/usr/bin/env python3
"""E7: rank-2 joint falsifier on 194040co6 (analytic |Sha| = 4).

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.

Candidate pinned firsthand on the LMFDB curve page itself,
https://www.lmfdb.org/EllipticCurve/Q/194040co6/ (Cremona label
194040co6, LMFDB label 194040.cu1), read 2026-12-05:

  E: y^2 = x^3 - 456382227 x - 3752677112114, conductor N = 194040
     = 2^3 * 3^2 * 5 * 7^2 * 11, Delta = 4260366878423040 > 0
     (two real components).
  Analytic rank 2, Mordell-Weil rank 2, MW group Z^2 x Z/2.
  Generators P1 = (255990, 129052966), hhat = 10.55404031325490666;
             P2 = (618065/16, 385385049/64),
             hhat = 10.56692255217997629;
             torsion generator (-12334, 0), order 2.
  Tamagawa product 4: c_2 = 1 (II* additive), c_3 = 2 (I_2* additive),
  c_5 = 1 (I_1 split), c_7 = 2 (I_2* additive), c_11 = 1 (I_1 nonsplit).
  Analytic order of Sha = 4 (rounded); L^(2)(E,1)/2! =
  13.986523334740838047212587495, Omega_E = 0.03266385009996181443,
  Reg = 107.04894931198870633224499118 (tabulated cross-checks only).

This is the candidate Phase 5 could not pin: the first rank-2 curve
with tabulated analytic |Sha| > 1 (literature lead: first appearance
at conductor 194040 with |Sha| = 4; the label and all invariants
above were verified on the LMFDB page, not taken from the lead).

BSD predicts, at rank 2,
  L''(E,1)/2 = Omega_E * Reg_E * |Sha| * prod c_p / |tors|^2,
with Reg_E the determinant of the 2x2 Neron-Tate Gram matrix of a
saturated basis. So Q = [L''(E,1)/2] * |tors|^2 / (Omega_E * Reg *
prod c_p) must land at the tabulated analytic |Sha| = 4. A lattice
index k in the basis would move Q to 4k^2 or 4/k^2 (16 or 1 for
k = 2); a wrong off-diagonal pairing moves Reg and hence Q off 4 by
a non-square factor. Unlike Phase 5 (|Sha| = 1), the Sha factor and
the Gram determinant are stressed jointly here.

Computed here: a_n by the corrected machinery of bsd_e4_sha_571a1.py
(brute-force cross-checks p <= 23, covering every bad prime);
L''(E,1)/2 by the incomplete-gamma Lambda series (bsd_e3) with
numerical second differentiation at s = 1, w = +1; Omega_E by the
real period integral with the short-model differential dx/(2y):
Delta > 0, roots e1 < e2 < e3, E(R) has two components and
Omega_E = int_{E(R)} |dx/(2y)| = int_{e1}^{e2} dx/y + int_{e3}^inf
dx/y (both pieces computed and summed); canonical heights
hhat(P1), hhat(P2), hhat(P1+P2) by exact Fraction doubling with gcd
reduction, pairing by polarization, Reg = Gram determinant, with
Silverman-scale truncation errors propagated to Q. 7 doublings:
the tabulated heights are ~10.55, so 8 doublings would carry
~10^5-digit integers; 7 already puts the truncation error orders
of magnitude below the gap between 4 and the nearest saturation
alternatives (16 and 1).
Assumptions, explicit: rank 2, generator saturation, torsion order
2, Tamagawa numbers at the additive primes 2, 3, 7, and analytic
|Sha| = 4 as target are tabulated inputs (LMFDB). The multiplicative
Tamagawa numbers at 5 and 11, L''(E,1)/2, Omega_E, and the Gram
matrix are computed here; tabulated values are cross-checks only.
Q = 4 is consistency with the tabulated saturation and Sha jointly,
not a proof of either: an unsaturated basis with index k and
|Sha| = 4/k^2 would produce the same Q, and only the tabulated
saturation rules that out.
"""
import math
from fractions import Fraction

import mpmath as mp

from bsd_e1_special_values import disc_c4
from bsd_e4_sha_571a1 import a_n_table_fixed, a_p_bruteforce

mp.mp.dps = 50

A = (0, 0, 0, -456382227, -3752677112114)
N = 194040
W = +1
P1 = (Fraction(255990), Fraction(129052966))
P2 = (Fraction(618065, 16), Fraction(385385049, 64))
TORS = 2
TAMAGAWA_TABULATED = {2: 1, 3: 2, 5: 1, 7: 2, 11: 1}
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


def real_period():
    # y^2 = F(x) = x^3 - 456382227 x - 3752677112114; disc > 0, three
    # real roots e1 < e2 < e3; F >= 0 on [e1, e2] and [e3, inf).
    a3, a4 = A[3], A[4]
    # mp.polyroots does not converge on these coefficients; use the
    # exact root x = -12334 (the order-2 torsion point) and divide.
    r = -12334
    assert r ** 3 + a3 * r + a4 == 0
    # x^3 + a3 x + a4 = (x - r)(x^2 + r x + (a3 + r^2))
    b, c = mp.mpf(r), mp.mpf(a3 + r * r)
    discr = b * b - 4 * c
    assert discr > 0
    e2 = (-b - mp.sqrt(discr)) / 2
    e3 = (-b + mp.sqrt(discr)) / 2
    roots = sorted([mp.mpf(r), e2, e3])
    e1, e2, e3 = roots
    # Factored form throughout: the expanded cubic loses all
    # precision near the exact root e1 = -12334 (F ~ 1e13 scale).
    F = lambda x: (x - e1) * (x - e2) * (x - e3)

    def piece(lo, hi):
        # int_lo^hi dx/sqrt(F(x)) with endpoint singularities removed:
        # x = lo + t^2 on the first unit, x = hi - t^2 on the last
        # unit (if hi finite), plain quadrature between. Near lo the
        # t^2 factor is (x - lo) itself, so F/t^2 is the product of
        # the other two factors; near hi likewise with a sign.
        if hi != mp.inf and hi - lo < 2:
            # Narrow interval (here e2 - e1 ~ 0.012): x = lo + w sin^2
            # theta removes both endpoint singularities at once;
            # dx/sqrt(F) = 2 dtheta / sqrt(|x(theta) - e_other|).
            w = hi - lo
            other = [e for e in (e1, e2, e3) if e != lo and e != hi][0]
            return mp.re(mp.quad(
                lambda th: 2 / mp.sqrt(abs(lo + w * mp.sin(th) ** 2 - other)),
                [0, mp.pi / 2]))
        others_lo = [e for e in (e1, e2, e3) if e != lo]
        total = mp.mpf(0)
        total += mp.quad(
            lambda t: 2 / mp.sqrt(abs((lo + t * t - others_lo[0])
                                      * (lo + t * t - others_lo[1]))), [0, 1])
        if hi == mp.inf:
            total += mp.quad(lambda x: 1 / mp.sqrt(F(x)), [lo + 1, mp.inf])
        else:
            others_hi = [e for e in (e1, e2, e3) if e != hi]
            total += mp.quad(lambda x: 1 / mp.sqrt(F(x)), [lo + 1, hi - 1])
            total += mp.quad(
                lambda t: 2 / mp.sqrt(abs((hi - t * t - others_hi[0])
                                          * (hi - t * t - others_hi[1]))), [0, 1])
        return mp.re(total)

    oval = piece(e1, e2)
    ident = piece(e3, mp.inf)
    # Short model: invariant differential dx/(2y); each real component
    # traverses its interval twice, so int over a component = the
    # dx/y integral over its interval. Omega_E = sum over components.
    return oval + ident, oval, ident, roots


def main():
    print("E7 rank-2 joint falsifier on 194040co6 -- NUMERICAL only")
    print("BSD is OPEN; this checks machinery + saturation vs tabulated Sha.\n")
    print("Candidate pinned firsthand: LMFDB 194040.cu1 (Cremona 194040co6),")
    print("analytic Sha = 4 (rounded) on the curve page itself.\n")

    P12 = add(P1, P2)
    print(f"P1 on E: {on_curve(P1)}, P2 on E: {on_curve(P2)}, P1+P2 on E: {on_curve(P12)}")
    print(f"torsion (-12334, 0) on E: {on_curve((Fraction(-12334), Fraction(0)))}")

    disc, c4 = disc_c4(A)
    print(f"discriminant = {disc}")
    an, ap = a_n_table_fixed(A, 8000)
    print("a_p (p<=23):", {p: ap[p] for p in sorted(ap) if p <= 23})
    print("a_p brute-force cross-check (p<=23):",
          all(ap[p] == a_p_bruteforce(A, p) for p in sorted(ap) if p <= 23))
    print("bad-prime a_p:", {p: ap[p] for p in (2, 3, 5, 7, 11)},
          "(additive 2,3,7 -> 0; split 5 -> +1; nonsplit 11 -> -1)")

    tam = dict(TAMAGAWA_TABULATED)
    for p in (5, 11):
        n = ord_p(disc, p)
        c = n if ap[p] == 1 else (1 if n % 2 == 1 else 2)
        print(f"p={p}: ord_p(Delta)={n}, a_p={ap[p]}, c_p computed={c}, tabulated={tam[p]}")
        assert c == tam[p]
    prod_c = math.prod(tam.values())
    print(f"prod c_p = {prod_c} (additive c_2, c_3, c_7 tabulated from LMFDB local data)")

    L1 = L_value(an, mp.mpf(1))
    Lp1 = mp.diff(lambda s: L_value(an, s), mp.mpf(1), n=1)
    Lpp = mp.diff(lambda s: L_value(an, s), mp.mpf(1), n=2)
    print(f"\nL(E,1)   = {mp.nstr(L1, 8)}  (expect 0, analytic rank 2)")
    print(f"L'(E,1)  = {mp.nstr(Lp1, 8)}  (expect 0)")
    print(f"L''(E,1)/2 = {mp.nstr(Lpp / 2, 15)}")
    print("tabulated L^(2)(E,1)/2! = 13.986523334740838047212587495 (LMFDB, cross-check only)")

    omega, oval, ident, roots = real_period()
    print(f"\nreal roots e1,e2,e3 = {[mp.nstr(r, 12) for r in roots]}")
    print(f"oval piece int_e1^e2 dx/y = {mp.nstr(oval, 15)}")
    print(f"identity piece int_e3^inf dx/y = {mp.nstr(ident, 15)}")
    print(f"Omega_E = sum = {mp.nstr(omega, 15)}")
    print("tabulated Omega_E = 0.032663850099961814433934229010 (LMFDB, cross-check only)")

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
    print("tabulated Reg = 107.04894931198870633224499118 (LMFDB, cross-check only)")
    print("tabulated hhat(P1) = 10.554040313254906660475928086, hhat(P2) = 10.566922552179976296880122729")

    Q = (Lpp / 2) * TORS ** 2 / (omega * mp.mpf(reg) * prod_c)
    rel = dreg / reg
    print(f"\nQ = [L''(E,1)/2]*|tors|^2/(Omega_E*Reg*prod c_p) = {mp.nstr(Q, 15)}")
    print(f"height-truncation relative error ~ {rel:.2e} -> Q uncertainty ~ {float(Q)*rel:.2e}")
    print("Q = 4 iff BSD identity holds with |Sha| = 4 and the basis saturated;")
    print("Q = 16 or 1 would expose lattice index 2; off 4 by a non-square")
    print("factor would expose an off-diagonal pairing error.")


if __name__ == "__main__":
    main()
