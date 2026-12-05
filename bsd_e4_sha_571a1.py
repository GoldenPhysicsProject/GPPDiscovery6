#!/usr/bin/env python3
"""E4: Sha-sensitivity quotient on 571a1 (rank 0, |Sha| predicted 4).

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.

CORRECTION to the Phase 2 memo: 571a1 has rank 0, not rank 1
(Magma handbook example: "a curve of conductor 571, which has rank 0
and nontrivial Tate-Shafarevich group"; 2-descent gives
Sha[2] = (Z/2)^2 exactly, Cassels-Tate pairing nondegenerate).
That makes this a cleaner Sha falsifier than the memo envisaged:
with rank 0 there is no generator and no saturation input at all.
BSD predicts

  L(E,1) = Omega_E * Reg_E * |Sha| * prod c_p / |E(Q)_tors|^2,
  Reg_E = 1 (empty determinant),

so the quotient Q = L(E,1) * |tors|^2 / (Omega_E * prod c_p)
must land at |Sha| = 4 if the pipeline is right. Landing at 1 would
expose a pipeline error (period/Tamagawa/L-value); landing elsewhere
would expose a wrong input. Q = 4 is a machinery check against the
tabulated/analytic Sha value, not a proof that |Sha| = 4: descent
proves the 2-primary part is exactly (Z/2)^2; the full order 4 is
the BSD/analytic prediction.

Curve 571a1: y^2 + y = x^3 - x^2 - 929x - 10595, conductor 571.
Computed here: discriminant and ord_571(Delta); split/nonsplit at 571
from the tangent cone (a_571); c_571 from Kodaira I_n rules;
a_n by point counts + Hecke recurrence (bsd_e1_special_values.py);
L(E,1) by the w=+1 series (w cross-checked: L(E,1) != 0 forces
w = +1, and a_571 = +1 split gives w = +1 for prime conductor);
Omega_E by the real period integral; absence of rational 2-torsion
by rational-root test on the cubic.
Tabulated assumptions, explicit: rank 0 and |E(Q)_tors| = 1
(Magma handbook: TorsionSubgroup trivial, analytic rank 0; rank 0
also follows from L(E,1) != 0 by Kolyvagin, a theorem, but that
implication is cited, not reproved here).
"""
import math

import mpmath as mp
from fractions import Fraction

from bsd_e1_special_values import disc_c4, a_p, primes_upto


def a_p_bruteforce(a, p):
    """a_p by direct point count over F_p (valid also at p=2, where the
    completing-the-square Legendre count in bsd_e1_special_values.py
    fails: y -> 2y+a3 is not a bijection mod 2. That latent bug gives
    a_2 = -2 for 571a1; the true value is 0. It did not bite on
    11a1/37a1/389a1, where the two counts happen to agree.)"""
    a1, a2, a3, a4, a6 = a
    count = 1  # point at infinity
    for x in range(p):
        rhs = (x ** 3 + a2 * x * x + a4 * x + a6) % p
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y) % p == rhs:
                count += 1
    return p + 1 - count


def a_n_table_fixed(a, nmax):
    disc, _ = disc_c4(a)
    an = [0] * (nmax + 1)
    an[1] = 1
    ap = {}
    for p in primes_upto(nmax):
        ap[p] = a_p_bruteforce(a, p) if p == 2 else a_p(a, p)
        pk = p
        prev2, prev1 = 1, ap[p]
        if pk <= nmax:
            an[pk] = prev1
        while pk * p <= nmax:
            pk *= p
            if disc % p == 0:
                val = ap[p] ** int(round(math.log(pk, p)))
            else:
                val = ap[p] * prev1 - p * prev2
            an[pk] = val
            prev2, prev1 = prev1, val
    for n in range(2, nmax + 1):
        if an[n] != 0:
            continue
        m, fac = n, 1
        for p in primes_upto(n):
            if p * p > m:
                break
            if m % p == 0:
                pk = 1
                while m % p == 0:
                    m //= p
                    pk *= p
                fac *= an[pk]
        if m > 1:
            fac *= an[m]
        an[n] = fac
    return an, ap

mp.mp.dps = 40

A = (0, -1, 1, -929, -10595)
N = 571


def ord_p(n, p):
    n = abs(n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def real_period():
    # Y = 2y+1, Y^2 = F(x) = 4x^3 - 4x^2 - 3716x - 42379; omega = dx/Y.
    coeffs = [4, -4, -3716, -42379]
    roots = [r for r in mp.polyroots(coeffs) if abs(mp.im(r)) < 1e-25]
    roots = sorted([mp.re(r) for r in roots])
    F = lambda x: 4 * x ** 3 - 4 * x ** 2 - 3716 * x - 42379
    if len(roots) == 1:
        e = roots[0]
        omega = 2 * mp.quad(lambda x: 1 / mp.sqrt(F(x)), [e, mp.inf])
        return omega, roots, "one component (disc < 0)"
    e1, e2, e3 = roots
    omega = 2 * (mp.quad(lambda x: 1 / mp.sqrt(-F(x)), [e1, e2])
                 + mp.quad(lambda x: 1 / mp.sqrt(F(x)), [e3, mp.inf]))
    return omega, roots, "two components (disc > 0)"


def has_rational_2torsion():
    # Rational 2-torsion iff F(x) = 4x^3 - 4x^2 - 3716x - 42379 has a
    # rational root p/q with p | 42379, q | 4.
    def divisors(n):
        return [d for d in range(1, n + 1) if n % d == 0]
    for p in divisors(42379):
        for q in (1, 2, 4):
            for s in (1, -1):
                x = Fraction(s * p, q)
                if 4 * x ** 3 - 4 * x ** 2 - 3716 * x - 42379 == 0:
                    return True, x
    return False, None


def main():
    print("E4 Sha-sensitivity quotient on 571a1 -- NUMERICAL evidence only")
    print("BSD is OPEN; this checks machinery against tabulated Sha.\n")

    disc, c4 = disc_c4(A)
    n571 = ord_p(disc, 571)
    print(f"discriminant = {disc}")
    print(f"ord_571(Delta) = {n571}  (conductor exponent 1 => multiplicative I_{n571})")

    a571 = a_p(A, 571)
    split = (a571 == 1)
    print(f"a_571 = {a571}  ({'split' if split else 'nonsplit'} multiplicative)")
    if split:
        c571 = n571
    else:
        c571 = 1 if n571 % 2 == 1 else 2
    print(f"c_571 = {c571}  (Kodaira I_{n571}, {'split: c=n' if split else 'nonsplit'})")

    two_tors, root = has_rational_2torsion()
    print(f"rational 2-torsion present: {two_tors} (computed; full |tors|=1 tabulated)")

    an, ap = a_n_table_fixed(A, 4000)
    print("a_p (p<=23):", {p: ap[p] for p in sorted(ap) if p <= 23})
    print("a_p brute-force cross-check (p<=23):",
          all(ap[p] == a_p_bruteforce(A, p) for p in sorted(ap) if p <= 23))
    c = 2 * mp.pi / mp.sqrt(N)
    L1 = 2 * sum(mp.mpf(an[n]) / n * mp.e ** (-c * n)
                 for n in range(1, len(an)) if an[n] != 0)
    print(f"\nL(E,1) = {mp.nstr(L1, 15)}  (w=+1 series; nonzero => w=+1 consistent)")

    omega, roots, comp = real_period()
    print(f"real roots of F: {[mp.nstr(r, 10) for r in roots]}  [{comp}]")
    print(f"Omega_E = {mp.nstr(omega, 15)}")

    tors = 1
    Q = L1 * tors ** 2 / (omega * c571)
    print(f"\nBSD quotient Q = L(E,1)*|tors|^2/(Omega_E*c_571) = {mp.nstr(Q, 15)}")
    print("Reg_E = 1 (rank 0). Q = 4 iff BSD identity holds with |Sha| = 4;")
    print("Q = 1 would expose a pipeline error. Descent proves Sha[2] = (Z/2)^2;")
    print("full |Sha| = 4 is the analytic/BSD prediction, assumed as target.")


if __name__ == "__main__":
    main()
