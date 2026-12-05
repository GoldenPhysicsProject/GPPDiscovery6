#!/usr/bin/env python3
"""E9: rank-2 joint falsifier on 226005g3 (analytic |Sha| = 4), third curve.

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.

Candidate pinned firsthand on the LMFDB curve page itself,
https://www.lmfdb.org/EllipticCurve/Q/226005g3/ (Cremona label
226005g3, LMFDB label 226005.b5), read 2026-12-05:

  Minimal model E: y^2 + x y + y = x^3 + x^2 - 268695 x + 67104702
  ([1, 1, 1, -268695, 67104702]), conductor N = 226005
  = 3 * 5 * 13 * 19 * 61, minimal discriminant
  Delta = -710275594654926105 = -3 * 5 * 13 * 19 * 61^8 < 0
  (semistable, one real component).
  Short model (page's minimize line): y^2 = x^3 - 348228747 x
  + 3136060416006, via X = 36 x + 15, Y = 216 y + 108 x + 108
  (checked against the page's three generator coordinates).
  Analytic rank 2, Mordell-Weil rank 2, MW group Z^2 x Z/4.
  Generators (minimal model) P1 = (620, 11493),
  hhat = 2.9940339823113973992402116374;
  P2 = (4890, 337721), hhat = 4.9249686912640450066166597085;
  torsion generator (315, 3563), order 4.
  Short-model generators P1 = (22335, 2549556),
  P2 = (176055, 73475964), torsion (11355, 803736).
  Tamagawa product 8: c_3 = 1 (I_1 nonsplit), c_5 = 1 (I_1 split),
  c_13 = 1 (I_1 split), c_19 = 1 (I_1 nonsplit),
  c_61 = 8 (I_8 split) -- all multiplicative.
  Analytic order of Sha = 4 (rounded); L^(2)(E,1)/2! =
  7.6274429064424112181080828641, Omega_E =
  0.26978528973117886465396571154, Reg = 14.136135654472850039729699307
  (tabulated cross-checks only).

Search path, for the record: web search surfaced the same Delaunay
finite-size lead table as Phases 6-7, whose row names 226005g3 at
conductor 226005 (|Sha| = 4, Reg ~ 14.14, Omega ~ 0.2698,
prod c_p = 8, |tors| = 4); every invariant above was then verified
on the LMFDB page, not taken from the lead.

BSD predicts, at rank 2,
  L''(E,1)/2 = Omega_E * Reg_E * |Sha| * prod c_p / |tors|^2,
with Reg_E the determinant of the 2x2 Neron-Tate Gram matrix of a
saturated basis. So Q = [L''(E,1)/2] * |tors|^2 / (Omega_E * Reg *
prod c_p) must land at the tabulated analytic |Sha| = 4. This curve
stresses |tors|^2 = 16 (Phases 6-7 had torsion order 2) and a larger
Tamagawa product (8, with a single c_61 = 8), separating the torsion
and local factors from the Sha factor. A lattice index k in the
basis would move Q to 4k^2 or 4/k^2 (16 or 1 for k = 2); a wrong
off-diagonal pairing moves Reg and hence Q off 4 by a non-square
factor; a torsion-order error moves Q by a factor 4 or 1/4.

Computed here: a_n by the corrected machinery of bsd_e4_sha_571a1.py
on the minimal model (brute-force cross-checks p <= 23 and p = 61,
covering every bad prime); all five Tamagawa numbers from
ord_p(Delta_min) and a_p (all multiplicative, so no tabulated
Tamagawa input); L''(E,1)/2 by the incomplete-gamma Lambda series
(bsd_e3) with a five-point stencil second derivative at s = 1
(h = 1/64 and 1/128, Richardson-extrapolated, spread printed;
mp.diff n=2 on this series did not finish in 260 s in this
environment, so the stencil replaces it -- same Lambda series,
same s = 1 evaluation), w = +1
(local root numbers +1,-1,-1,+1,-1 at 3,5,13,19,61 times w_inf
= -1 give w = +1); Omega_E by the real period integral on the short
model: Delta < 0, one real root e1, F = (x - e1)((x - alpha)^2 +
beta^2) factored throughout, endpoint t^2 substitution at e1. The
Neron differential is omega = dx/(2y + x + 1) = 6 * dX/(2Y) under
X = 36x + 15, Y = 216y + 108x + 108 (2Y = 216(2y + x + 1), dX = 36
dx), so Omega_E = 6 * int_{e1}^inf dX/Y, cross-checked against the
minimal-model integral int dx/sqrt(g(x)), g(x) = x^3 + x^2 - 268695 x
+ 67104702 + (x+1)^2/4; canonical heights hhat(P1), hhat(P2),
hhat(P1+P2) by exact Fraction doubling with gcd reduction on the
short model, pairing by polarization, Reg = Gram determinant, with
Silverman-scale truncation errors propagated to Q. 7 doublings, as
in E7/E8.
Assumptions, explicit: rank 2, generator saturation, torsion order
4, and analytic |Sha| = 4 as target are tabulated inputs (LMFDB).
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

A_MIN = (1, 1, 1, -268695, 67104702)
A = (0, 0, 0, -348228747, 3136060416006)  # short model
N = 226005
W = +1
P1 = (Fraction(22335), Fraction(2549556))
P2 = (Fraction(176055), Fraction(73475964))
TORS_PT = (Fraction(11355), Fraction(803736))
TORS = 4
BAD = (3, 5, 13, 19, 61)
TAMAGAWA_TABULATED = {3: 1, 5: 1, 13: 1, 19: 1, 61: 8}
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


def _piece_one_root(e1, alpha, beta):
    # int_{e1}^inf dx/sqrt((x-e1)((x-alpha)^2+beta^2)): endpoint
    # singularity at e1 removed by x = e1 + t^2 on the first unit
    # (E7/E8 shape), plain quadrature on the factored integrand
    # from e1+1 to infinity.
    quad_factor = lambda x: (x - alpha) ** 2 + beta ** 2
    total = mp.quad(
        lambda t: 2 / mp.sqrt(quad_factor(e1 + t * t)), [0, 1])
    total += mp.quad(
        lambda x: 1 / mp.sqrt((x - e1) * quad_factor(x)),
        [e1 + 1, mp.inf])
    return mp.re(total)


def real_period():
    # Short model y^2 = F(x) = x^3 - 348228747 x + 3136060416006;
    # disc < 0, one real root e1. F = (x - e1)(x^2 + e1 x + (a3 +
    # e1^2)) with the quadratic factor (x - alpha)^2 + beta^2.
    a3, a4 = A[3], A[4]
    F = lambda x: x ** 3 + a3 * x + a4
    e1 = mp.findroot(F, mp.mpf(-22130))
    assert abs(F(e1)) < mp.mpf('1e-30') * abs(a4)
    # quadratic x^2 + e1 x + (a3 + e1^2): alpha = -e1/2,
    # beta^2 = (a3 + e1^2) - e1^2/4.
    alpha = -e1 / 2
    beta2 = a3 + e1 ** 2 - e1 ** 2 / 4
    assert beta2 > 0
    beta = mp.sqrt(beta2)
    ident = _piece_one_root(e1, alpha, beta)
    # Neron differential omega = dx/(2y + x + 1) = 6 dX/(2Y) under
    # X = 36x + 15, Y = 216y + 108x + 108 (derived, not fitted:
    # 2Y = 216(2y + x + 1) and dX = 36 dx). One real component, so
    # Omega_E = 6 * int_{e1}^inf dX/Y.
    omega = 6 * ident
    # Cross-check on the minimal model: (y + (x+1)/2)^2 = g(x) =
    # x^3 + x^2 - 268695 x + 67104702 + (x+1)^2/4, omega =
    # dx/(2 sqrt(g)), root x = (X - 15)/36; Omega_E = int dx/sqrt(g)
    # over [g1, inf) with g factored as (x-g1)((x-ag)^2 + bg^2).
    g1 = (e1 - 15) / 36
    ag = (alpha - 15) / 36
    bg = beta / 36
    omega_min = _piece_one_root(g1, ag, bg)
    return omega, ident, (e1, alpha, beta), omega_min


def main():
    print("E9 rank-2 joint falsifier on 226005g3 -- NUMERICAL only")
    print("BSD is OPEN; this checks machinery + saturation vs tabulated Sha.\n")
    print("Candidate pinned firsthand: LMFDB 226005.b5 (Cremona 226005g3),")
    print("analytic Sha = 4 (rounded) on the curve page itself.\n")

    P12 = add(P1, P2)
    print(f"P1 on E: {on_curve(P1)}, P2 on E: {on_curve(P2)}, P1+P2 on E: {on_curve(P12)}")
    T2 = add(TORS_PT, TORS_PT)
    T4 = add(T2, T2) if T2 is not None else None
    print(f"torsion point on E: {on_curve(TORS_PT)}, 2T != O: {T2 is not None}, "
          f"4T = O: {T4 is None} (order 4, |tors|^2 = 16)")

    disc_min, _ = disc_c4(A_MIN)
    disc_short, _ = disc_c4(A)
    print(f"minimal discriminant = {disc_min}, short-model discriminant = {disc_short}")
    an, ap = a_n_table_fixed(A_MIN, 8000)
    print("a_p (p<=23):", {p: ap[p] for p in sorted(ap) if p <= 23})
    print("a_p brute-force cross-check (p<=23 and p=61):",
          all(ap[p] == a_p_bruteforce(A_MIN, p)
              for p in sorted(ap) if p <= 23 or p == 61))
    print("bad-prime a_p:", {p: ap[p] for p in BAD},
          "(split 5,13,61 -> +1; nonsplit 3,19 -> -1)")

    tam = {}
    for p in BAD:
        n = ord_p(disc_min, p)
        c = n if ap[p] == 1 else (1 if n % 2 == 1 else 2)
        tam[p] = c
        print(f"p={p}: ord_p(Delta)={n}, a_p={ap[p]}, c_p computed={c}, tabulated={TAMAGAWA_TABULATED[p]}")
        assert c == TAMAGAWA_TABULATED[p]
    prod_c = math.prod(tam.values())
    print(f"prod c_p = {prod_c} (all five computed; semistable, no tabulated Tamagawa input)")

    # Five-point stencil derivatives of the Lambda series at s = 1.
    # mp.diff n=2 on this series did not finish in 260 s here; the
    # stencil uses 5 evaluations per h, two h values, Richardson
    # extrapolation (stencil error O(h^4)), spread printed as the
    # numerical-error witness.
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
    print("tabulated L^(2)(E,1)/2! = 7.6274429064424112181080828641 (LMFDB, cross-check only)")

    omega, ident, (e1, alpha, beta), omega_min = real_period()
    print(f"\nreal root e1 = {mp.nstr(e1, 15)}, quadratic factor (x - {mp.nstr(alpha, 12)})^2 + {mp.nstr(beta, 12)}^2")
    print(f"identity piece int_e1^inf dx/y = {mp.nstr(ident, 15)}")
    print(f"Omega_E = 6*ident = {mp.nstr(omega, 15)}")
    print(f"Omega_E minimal-model cross-check = {mp.nstr(omega_min, 15)}")
    print("tabulated Omega_E = 0.26978528973117886465396571154 (LMFDB, cross-check only)")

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
    print("tabulated Reg = 14.136135654472850039729699307 (LMFDB, cross-check only)")
    print("tabulated hhat(P1) = 2.9940339823113973992402116374, hhat(P2) = 4.9249686912640450066166597085")

    Q = Lpp2 * TORS ** 2 / (omega * mp.mpf(reg) * prod_c)
    rel = dreg / reg
    print(f"\nQ = [L''(E,1)/2]*|tors|^2/(Omega_E*Reg*prod c_p) = {mp.nstr(Q, 15)}")
    print(f"height-truncation relative error ~ {rel:.2e} -> Q uncertainty ~ {float(Q)*rel:.2e}")
    print("Q = 4 iff BSD identity holds with |Sha| = 4 and the basis saturated;")
    print("Q = 16 or 1 would expose lattice index 2; Q = 1 or 16 by a factor 4")
    print("would also expose a torsion-order error; off 4 by a non-square")
    print("factor would expose an off-diagonal pairing error.")


if __name__ == "__main__":
    main()
