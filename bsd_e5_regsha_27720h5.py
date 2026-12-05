#!/usr/bin/env python3
"""E5: joint regulator+Sha quotient on 27720h5 (rank 1, analytic Sha = 4).

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.

Candidate selection (LMFDB, Cremona label 27720h5 / LMFDB 27720.o3,
https://www.lmfdb.org/EllipticCurve/Q/27720h5/ , read 2026-12-04):
  E: y^2 = x^3 - 905763 x + 689592062, conductor N = 27720
     = 2^3 * 3^2 * 5 * 7 * 11, discriminant < 0 (one real component).
  Analytic rank 1, Mordell-Weil rank 1, MW group Z + Z/2.
  Generator P = (-1607/4, 251541/8), tabulated height 7.621924953854475.
  Torsion order 2 (point (-1214, 0)).
  Tamagawa product 4: c_2=1 (II*), c_3=2 (I_2*), c_5=2 (I_16 nonsplit),
  c_7=1 (I_1 split), c_11=1 (I_1 nonsplit).
  Analytic order of Sha = 4 (rounded), L'(E,1) = 4.950621254300267,
  Omega_E = 0.162380936714573 (tabulated cross-checks only).

BSD predicts, at rank 1,
  L'(E,1) = Omega_E * Reg_E * |Sha| * prod c_p / |E(Q)_tors|^2,
  Reg_E = hhat(P) for a saturated generator P,
so Q = L'(E,1) * |tors|^2 / (Omega_E * Reg * prod c_p) must land at 4.
If the tabulated generator were unsaturated with index k (i.e. the true
generator is P/k, height smaller by k^2), Q would land at 4*k^2; if P
were k times a generator the other way, 4/k^2. Q = 4 within height
truncation error is consistency with the tabulated analytic Sha and
with saturation jointly; it proves neither.

Computed here: a_n by the corrected machinery of bsd_e4_sha_571a1.py
(brute-force a_2, brute-force cross-checks p <= 23); L'(E,1) by the
w = -1 E_1 series; Omega_E by the real period integral; canonical
height hhat(P) by the doubling limit (1/4^n) log H(x(2^n P)) with
geometric extrapolation and an explicit truncation estimate.
Assumptions, explicit: rank 1, generator saturation, torsion order 2,
Tamagawa numbers at the additive primes 2 and 3, and analytic
|Sha| = 4 as target are tabulated inputs (LMFDB). The multiplicative
Tamagawa numbers at 5, 7, 11 are cross-checked here from ord_p(Delta)
and a_p. Root number w = -1 is consistent with analytic rank 1.
"""
import math
from fractions import Fraction

import mpmath as mp

from bsd_e1_special_values import disc_c4, primes_upto
from bsd_e4_sha_571a1 import a_n_table_fixed, a_p_bruteforce

mp.mp.dps = 40

A = (0, 0, 0, -905763, 689592062)
N = 27720
P = (Fraction(-1607, 4), Fraction(251541, 8))
TORS = 2
TAMAGAWA_TABULATED = {2: 1, 3: 2, 5: 2, 7: 1, 11: 1}


def ord_p(n, p):
    n = abs(n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def real_period():
    # y^2 = F(x) = x^3 - 905763 x + 689592062; disc < 0, one real root.
    coeffs = [1, 0, -905763, 689592062]
    roots = [r for r in mp.polyroots(coeffs) if abs(mp.im(r)) < 1e-25]
    roots = sorted([mp.re(r) for r in roots])
    assert len(roots) == 1, roots
    # The unique real root is exactly e = -1214 (the rational 2-torsion
    # x-coordinate): F(x) = (x + 1214)(x^2 - 1214 x + 568033) exactly,
    # verified in integer arithmetic below. Factored form avoids
    # catastrophic cancellation in F(e + t^2) for tiny t.
    assert (-1214) ** 3 - 905763 * (-1214) + 689592062 == 0
    # (x+1214)(x^2-1214x+568033) = x^3 + (568033-1214^2) x + 1214*568033
    assert 568033 - 1214 ** 2 == -905763 and 1214 * 568033 == 689592062
    e = mp.mpf(-1214)
    F = lambda x: (x + 1214) * (x * x - 1214 * x + 568033)
    # Remove the endpoint singularity with x = e + t^2 on [e, e+10],
    # then integrate the smooth tail directly.
    def near_integrand(t):
        # F(e + t^2) = t^2 * G(e + t^2) with G the quadratic factor;
        # 2t/sqrt(F) = 2/sqrt(G), no cancellation at t = 0.
        x = e + t * t
        return 2 / mp.sqrt(x * x - 1214 * x + 568033)
    near = mp.quad(near_integrand, [0, mp.sqrt(10)])
    tail = mp.quad(lambda x: 1 / mp.sqrt(F(x)), [e + 10, mp.inf])
    # Short model: invariant differential is dx/(2y). The real locus
    # (one component, disc < 0) traverses [e, inf) twice, so
    # Omega_E = 2 * int_e^inf dx/(2y) = int_e^inf dx/y.
    omega = near + tail
    return omega, e


def double_point(Pt):
    x, y = Pt
    lam = (3 * x * x + A[3]) / (2 * y)
    x2 = lam * lam - 2 * x
    return (x2, lam * (x - x2) - y)


def canonical_height(Pt, steps=8):
    # Exact Fraction doubling. h_n = log H(x(2^n P))/4^n with
    # H = max(|num|, den) of the reduced x-coordinate. Truncation:
    # |hhat(P) - h_n| <= C/4^n with C = (1/12) log|Delta| + log 2
    # (Silverman height-difference bound, used as an error scale).
    # Unreduced projective duplication was tried and rejected: the
    # pair accumulates a common factor 3 per step here, shifting the
    # limit by exactly log 3 -- recorded in the Phase 4 memo.
    hs = []
    Q = Pt
    for n in range(steps + 1):
        x = Q[0]
        hs.append(math.log(max(abs(x.numerator), x.denominator)) / (4 ** n))
        Q = double_point(Q)
    disc, _ = disc_c4(A)
    trunc_err = (math.log(abs(disc)) / 12 + math.log(2)) / (4 ** steps)
    return hs, hs[-1], trunc_err


def main():
    print("E5 joint regulator+Sha quotient on 27720h5 -- NUMERICAL only")
    print("BSD is OPEN; this checks machinery + saturation against tabulated Sha.\n")

    # P on curve?
    x, y = P
    lhs = y * y
    rhs = x ** 3 + A[3] * x + A[4]
    print(f"P = ({x}, {y}) on E: {lhs == rhs}")

    disc, c4 = disc_c4(A)
    print(f"discriminant = {disc}")
    an, ap = a_n_table_fixed(A, 6000)
    print("a_p (p<=23):", {p: ap[p] for p in sorted(ap) if p <= 23})
    print("a_p brute-force cross-check (p<=23):",
          all(ap[p] == a_p_bruteforce(A, p) for p in sorted(ap) if p <= 23))
    print("bad-prime a_p:", {p: ap[p] for p in (2, 3, 5, 7, 11)},
          "(additive 2,3 -> 0; nonsplit 5,11 -> -1; split 7 -> +1)")

    # Tamagawa cross-check at multiplicative primes from ord_p(Delta), a_p.
    tam = dict(TAMAGAWA_TABULATED)
    for p in (5, 7, 11):
        n = ord_p(disc, p)
        if ap[p] == 1:
            c = n
        else:
            c = 1 if n % 2 == 1 else 2
        print(f"p={p}: ord_p(Delta)={n}, a_p={ap[p]}, c_p computed={c}, tabulated={tam[p]}")
        assert c == tam[p]
    prod_c = math.prod(tam.values())
    print(f"prod c_p = {prod_c} (additive c_2, c_3 tabulated from LMFDB local data)")

    c = 2 * mp.pi / mp.sqrt(N)
    Lp1 = 2 * sum(mp.mpf(an[n]) / n * mp.e1(c * n)
                  for n in range(1, len(an)) if an[n] != 0)
    print(f"\nL'(E,1) = {mp.nstr(Lp1, 15)}  (w=-1 E1 series, n<=6000)")
    print("tabulated L'(E,1) = 4.950621254300267 (LMFDB, cross-check only)")

    omega, e = real_period()
    print(f"real root e = {mp.nstr(e, 12)}")
    print(f"Omega_E = {mp.nstr(omega, 15)}")
    print("tabulated Omega_E = 0.162380936714573 (LMFDB, cross-check only)")

    hs, reg, trunc = canonical_height(P, steps=8)
    print("\ndoubling heights h_n = log H(x(2^n P))/4^n:")
    for i, h in enumerate(hs):
        print(f"  n={i}: {h:.12f}")
    print(f"Reg_E = hhat(P) ~ h_8 = {reg:.12f} +- {trunc:.2e} (Silverman trunc. bound)")
    print("tabulated Reg = 7.621924953854475 (LMFDB, cross-check only)")

    Q = Lp1 * TORS ** 2 / (omega * mp.mpf(reg) * prod_c)
    rel = trunc / reg
    print(f"\nQ = L'(E,1)*|tors|^2/(Omega_E*Reg*prod c_p) = {mp.nstr(Q, 15)}")
    print(f"height-truncation relative error ~ {rel:.2e} -> Q uncertainty ~ {float(Q)*rel:.2e}")
    print("Q = 4 iff BSD identity holds with |Sha| = 4 and P saturated;")
    print("Q = 4*k^2 or 4/k^2 would expose saturation index k.")


if __name__ == "__main__":
    main()
