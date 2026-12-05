#!/usr/bin/env python3
"""E3: regulator quotient on 389a1 (rank 2).

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.
This checks the BSD leading-coefficient identity numerically on a curve
where rank and generators are known, i.e. it tests our height/period/L-value
machinery against a known identity -- it does not test BSD itself.

Curve 389a1: y^2 + y = x^3 + x^2 - 2x, conductor 389, w = +1, rank 2,
trivial torsion, c_389 = 1 (ord_389(Delta) = 1).
BSD predicts:  L''(E,1)/2 = Omega_E * Reg_E * |Sha| * c_389 / |tors|^2.
We ASSUME |Sha| = 1 (tabulated value; Sha finiteness/value is not proved
here) and test whether the quotient Q = [L''(E,1)/2] / [Omega_E * Reg_E]
comes out 1.

Inputs and provenance:
- Generators P1 = (-1, 1), P2 = (0, 0): TABULATED input (standard/LMFDB
  generators for 389a1). We verify they lie on E and are independent
  (height Gram determinant > 0); saturation (index 1 in E(Q)/tors) is
  assumed from tables, not proved here.
- Canonical heights: computed here by the doubling limit
  hhat(P) = lim h(2^n P)/4^n with exact rational arithmetic (Fractions),
  h = log max(|num x|, den x). Pairing by polarization.
- L''(E,1): computed here from a_n (point counts + Hecke recurrence,
  bsd_e1_special_values.py) via the incomplete-gamma series for Lambda(s)
  and numerical differentiation at s = 1.
- Omega_E: computed here as the full real period integral of dx/(2y+1)
  over E(R) (two components, disc > 0): Omega = 4 * int_{e3}^inf dx/sqrt(f),
  f = 4x^3 + 4x^2 - 8x + 1, e3 = largest real root.
"""
import math
from fractions import Fraction

import mpmath as mp

from bsd_e1_special_values import a_n_table

mp.mp.dps = 40

A = (0, 1, 1, -2, 0)
N = 389
W = +1
P1 = (Fraction(-1), Fraction(1))
P2 = (Fraction(0), Fraction(0))


def on_curve(P):
    if P is None:
        return True
    x, y = P
    a1, a2, a3, a4, a6 = A
    return y * y + a1 * x * y + a3 * y == x ** 3 + a2 * x * x + a4 * x + a6


def add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    a1, a2, a3, a4, a6 = A
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and y1 + y2 + a1 * x2 + a3 == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / (2 * y1 + a1 * x1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    nu = y1 - lam * x1
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    y3 = -(lam + a1) * x3 - nu - a3
    return (x3, y3)


def naive_height(P):
    x = P[0]
    return mp.log(max(abs(x.numerator), x.denominator))


def canonical_height(P, doublings=7):
    Q = P
    for _ in range(doublings):
        Q = add(Q, Q)
    return naive_height(Q) / mp.mpf(4) ** doublings


def pairing(P, Q):
    return (canonical_height(add(P, Q)) - canonical_height(P) - canonical_height(Q)) / 2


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
    # f(x) = 4x^3 + 4x^2 - 8x + 1 (Y = 2y+1); roots e1<e2<e3, disc>0
    roots = sorted(
        [complex(r) for r in mp.polyroots([4, 4, -8, 1]) if abs(mp.im(r)) < 1e-30],
        key=lambda z: z.real,
    )
    e3 = mp.mpf(roots[-1].real)
    f = lambda x: 4 * x ** 3 + 4 * x ** 2 - 8 * x + 1
    half = mp.quad(lambda x: 1 / mp.sqrt(f(x)), [e3, mp.inf])
    return 4 * half, e3  # full Omega_E: 2 components x loop factor 2


def main():
    print("E3 regulator quotient on 389a1 -- NUMERICAL evidence only")
    print("BSD is OPEN; this checks machinery against a known identity.\n")
    print("P1 on curve:", on_curve(P1), " P2 on curve:", on_curve(P2),
          " P1+P2 on curve:", on_curve(add(P1, P2)))

    h11 = canonical_height(P1)
    h22 = canonical_height(P2)
    h12 = pairing(P1, P2)
    reg = h11 * h22 - h12 * h12
    print(f"hhat(P1) = {mp.nstr(h11, 15)}")
    print(f"hhat(P2) = {mp.nstr(h22, 15)}")
    print(f"<P1,P2>  = {mp.nstr(h12, 15)}")
    print(f"Regulator (Gram det) = {mp.nstr(reg, 15)}")
    # convergence check at one fewer doubling
    reg6 = (canonical_height(P1, 6) * canonical_height(P2, 6)
            - ((canonical_height(add(P1, P2), 6) - canonical_height(P1, 6)
                - canonical_height(P2, 6)) / 2) ** 2)
    print(f"Regulator at 6 doublings = {mp.nstr(reg6, 15)} (convergence check)")

    an, ap = a_n_table(A, 3000)
    L1 = L_value(an, mp.mpf(1))
    Lpp = mp.diff(lambda s: L_value(an, s), mp.mpf(1), n=2)
    print(f"\nL(E,1)   = {mp.nstr(L1, 8)}  (expect 0, rank 2)")
    print(f"L''(E,1) = {mp.nstr(Lpp, 15)}")
    print(f"L''(E,1)/2 = {mp.nstr(Lpp / 2, 15)}")

    omega, e3 = real_period()
    print(f"\nlargest real root e3 = {mp.nstr(e3, 15)}")
    print(f"Omega_E (full real period) = {mp.nstr(omega, 15)}")

    Q = (Lpp / 2) / (omega * reg)
    print(f"\nBSD quotient Q = [L''/2] / [Omega * Reg] = {mp.nstr(Q, 15)}")
    print("Assumptions: |Sha| = 1 (tabulated), c_389 = 1, |tors| = 1,")
    print("generators saturated (tabulated). Q = 1 iff BSD identity holds")
    print("with those inputs; deviation measures our numerical error only.")


if __name__ == "__main__":
    main()
