#!/usr/bin/env python3
"""E6: rank-2 joint falsifier on 209720a1 (nearest verifiable candidate).

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.

Candidate selection: the Phase 5 target was a rank-2 curve with
tabulated analytic |Sha| > 1 and a saturated basis. Searches on
2026-12-04/05 did not verify such a candidate firsthand from LMFDB
(rank-2 analytic Sha > 1 is rare; every rank-2 page opened showed
analytic Sha = 1). Per the task fallback, this run uses the nearest
verifiable rank-2 curve, 209720a1, verified firsthand at
https://www.lmfdb.org/EllipticCurve/Q/209720a1/ :

  E: y^2 = x^3 - 299047 x - 222470486, conductor N = 209720
     = 2^3 * 5 * 7^2 * 107, Delta = -19669442187500000000 < 0
     (one real component).
  Analytic rank 2, Mordell-Weil rank 2, MW group Z^2 (torsion order 1).
  Generators P1 = (1043, 24500), hhat = 0.8680501266282241;
             P2 = (793, 6250),  hhat = 1.0803851956574698.
  Tamagawa product 112: c_2 = 4 (I_1* additive), c_5 = 14 (I_14 split),
  c_7 = 2 (I_0* additive), c_107 = 1 (I_1 nonsplit).
  Analytic order of Sha = 1 (rounded); L^(2)(E,1)/2! =
  8.098240662063456, Omega_E = 0.09082821728755092,
  Reg = 0.7960711148616311 (tabulated cross-checks only).

BSD predicts, at rank 2,
  L''(E,1)/2 = Omega_E * Reg_E * |Sha| * prod c_p / |tors|^2,
with Reg_E the determinant of the 2x2 Neron-Tate Gram matrix of a
saturated basis. So Q = [L''(E,1)/2] * |tors|^2 / (Omega_E * Reg *
prod c_p) must land at the tabulated analytic |Sha| = 1. A lattice
index k in the basis (unsaturated generators) would move Q to k^2 or
1/k^2; a wrong off-diagonal pairing moves Reg and hence Q off 1 by a
non-square factor. This is the rank-2 failure mode Phase 4 named:
the covolume reading can fail through <P1,P2>, which rank 1 cannot
exhibit. With |Sha| = 1 the Sha factor itself is not stressed; the
Gram determinant and saturation are.

Computed here: a_n by the corrected machinery of bsd_e4_sha_571a1.py
(brute-force a_2, brute-force cross-checks p <= 23 and p = 107);
L''(E,1)/2 by the incomplete-gamma Lambda series (bsd_e3) with
numerical second differentiation at s = 1, w = +1; Omega_E by the
real period integral with the short-model differential dx/(2y)
(Phase 4 lesson: Omega_E = int_e^inf dx/y for one component);
canonical heights hhat(P1), hhat(P2), hhat(P1+P2) by exact Fraction
doubling with gcd reduction (Phase 4 lesson), pairing by
polarization, Reg = Gram determinant, with Silverman-scale
truncation errors propagated to Q.
Assumptions, explicit: rank 2, generator saturation, torsion order
1, Tamagawa numbers at the additive primes 2 and 7, and analytic
|Sha| = 1 as target are tabulated inputs (LMFDB). The multiplicative
Tamagawa numbers at 5 and 107, L''(E,1)/2, Omega_E, and the Gram
matrix are computed here; tabulated values are cross-checks only.
Q = 1 is consistency with the tabulated saturation and Sha jointly,
not a proof of either.
"""
import math
from fractions import Fraction

import mpmath as mp

from bsd_e1_special_values import disc_c4
from bsd_e4_sha_571a1 import a_n_table_fixed, a_p_bruteforce

mp.mp.dps = 50

A = (0, 0, 0, -299047, -222470486)
N = 209720
W = +1
P1 = (Fraction(1043), Fraction(24500))
P2 = (Fraction(793), Fraction(6250))
TORS = 1
TAMAGAWA_TABULATED = {2: 4, 5: 14, 7: 2, 107: 1}
STEPS = 8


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
    # y^2 = F(x) = x^3 - 299047 x - 222470486; disc < 0, one real root.
    coeffs = [1, 0, -299047, -222470486]
    roots = [r for r in mp.polyroots(coeffs) if abs(mp.im(r)) < 1e-30]
    roots = sorted([mp.re(r) for r in roots])
    assert len(roots) == 1, roots
    e = roots[0]
    F = lambda x: x ** 3 - 299047 * x - 222470486
    # Endpoint singularity removed with x = e + t^2 on [e, e+10]:
    # F(e+t^2) = t^2 * G(t) with G smooth; 2t/sqrt(F) = 2/sqrt(G).
    def near_integrand(t):
        return 2 / mp.sqrt(F(e + t * t) / (t * t)) if t != 0 else 2 / mp.sqrt(3 * e * e - 299047)
    near = mp.quad(near_integrand, [0, mp.sqrt(10)])
    tail = mp.quad(lambda x: 1 / mp.sqrt(F(x)), [e + 10, mp.inf])
    # Short model: invariant differential dx/(2y); one real component
    # traverses [e, inf) twice, so Omega_E = int_e^inf dx/y.
    return mp.re(near + tail), e


def main():
    print("E6 rank-2 joint falsifier on 209720a1 -- NUMERICAL only")
    print("BSD is OPEN; this checks machinery + saturation vs tabulated Sha.\n")
    print("Candidate note: no rank-2 |Sha| > 1 curve verified firsthand;")
    print("209720a1 (analytic Sha = 1) is the nearest verifiable fallback.\n")

    P12 = add(P1, P2)
    print(f"P1 on E: {on_curve(P1)}, P2 on E: {on_curve(P2)}, P1+P2 on E: {on_curve(P12)}")

    disc, c4 = disc_c4(A)
    print(f"discriminant = {disc}")
    an, ap = a_n_table_fixed(A, 8000)
    print("a_p (p<=23):", {p: ap[p] for p in sorted(ap) if p <= 23})
    print("a_p brute-force cross-check (p<=23):",
          all(ap[p] == a_p_bruteforce(A, p) for p in sorted(ap) if p <= 23))
    print(f"a_107 = {ap[107]}, brute-force: {a_p_bruteforce(A, 107)}")
    print("bad-prime a_p:", {p: ap[p] for p in (2, 5, 7, 107)},
          "(additive 2,7 -> 0; split 5 -> +1; nonsplit 107 -> -1)")

    tam = dict(TAMAGAWA_TABULATED)
    for p in (5, 107):
        n = ord_p(disc, p)
        c = n if ap[p] == 1 else (1 if n % 2 == 1 else 2)
        print(f"p={p}: ord_p(Delta)={n}, a_p={ap[p]}, c_p computed={c}, tabulated={tam[p]}")
        assert c == tam[p]
    prod_c = math.prod(tam.values())
    print(f"prod c_p = {prod_c} (additive c_2, c_7 tabulated from LMFDB local data)")

    L1 = L_value(an, mp.mpf(1))
    Lp1 = mp.diff(lambda s: L_value(an, s), mp.mpf(1), n=1)
    Lpp = mp.diff(lambda s: L_value(an, s), mp.mpf(1), n=2)
    print(f"\nL(E,1)   = {mp.nstr(L1, 8)}  (expect 0, analytic rank 2)")
    print(f"L'(E,1)  = {mp.nstr(Lp1, 8)}  (expect 0)")
    print(f"L''(E,1)/2 = {mp.nstr(Lpp / 2, 15)}")
    print("tabulated L^(2)(E,1)/2! = 8.098240662063456 (LMFDB, cross-check only)")

    omega, e = real_period()
    print(f"\nreal root e = {mp.nstr(e, 15)}")
    print(f"Omega_E = {mp.nstr(omega, 15)}")
    print("tabulated Omega_E = 0.09082821728755092 (LMFDB, cross-check only)")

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
    print("tabulated Reg = 0.7960711148616311 (LMFDB, cross-check only)")
    print("tabulated hhat(P1) = 0.8680501266282241, hhat(P2) = 1.0803851956574698")

    Q = (Lpp / 2) * TORS ** 2 / (omega * mp.mpf(reg) * prod_c)
    rel = dreg / reg
    print(f"\nQ = [L''(E,1)/2]*|tors|^2/(Omega_E*Reg*prod c_p) = {mp.nstr(Q, 15)}")
    print(f"height-truncation relative error ~ {rel:.2e} -> Q uncertainty ~ {float(Q)*rel:.2e}")
    print("Q = 1 iff BSD identity holds with |Sha| = 1 and the basis saturated;")
    print("Q = k^2 or 1/k^2 would expose lattice index k; off-1 by a non-square")
    print("factor would expose an off-diagonal pairing error.")


if __name__ == "__main__":
    main()
