#!/usr/bin/env python3
"""E1: reproduce L(11a1,1), L'(37a1,1), Nagao-style sums from scratch.

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.
Method: a_p from point counts (Legendre sum after completing the square;
bad primes via nonsingular point count), a_n by Hecke recurrence,
special values by the rapidly convergent series
  w=+1: L(E,1)  = 2 * sum_n (a_n/n) exp(-2*pi*n/sqrt(N))
  w=-1: L'(E,1) = 2 * sum_n (a_n/n) E_1(2*pi*n/sqrt(N))
Nagao-style sums S(X) = sum_{p<=X} a_p log p / p.
"""
import math
import mpmath as mp

mp.mp.dps = 30

CURVES = {
    "11a1": {"a": (0, -1, 1, -10, -20), "N": 11, "w": +1, "rank": 0},
    "37a1": {"a": (0, 0, 1, -1, 0), "N": 37, "w": -1, "rank": 1},
    "389a1": {"a": (0, 1, 1, -2, 0), "N": 389, "w": +1, "rank": 2},
}


def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0:2] = [False, False]
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = [False] * len(sieve[i * i :: i])
    return [i for i, ok in enumerate(sieve) if ok]


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def disc_c4(a):
    a1, a2, a3, a4, a6 = a
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    c4 = b2 * b2 - 24 * b4
    return disc, c4


def a_p_good(a, p):
    a1, a2, a3, a4, a6 = a
    # Y^2 = F(x) = 4(x^3+a2 x^2+a4 x+a6) + (a1 x + a3)^2 ; #E = 1 + sum_x (1+leg(F))
    total = 1
    for x in range(p):
        f = (4 * (x ** 3 + a2 * x * x + a4 * x + a6) + (a1 * x + a3) ** 2) % p
        total += 1 + legendre(f, p)
    return p + 1 - total


def a_p_bad(a, p):
    # Bad prime: locate singular point mod p; tangent-cone discriminant decides
    # split (+1) / nonsplit (-1) multiplicative, or additive (0) if disc=0.
    a1, a2, a3, a4, a6 = a
    for x in range(p):
        rhs = (x ** 3 + a2 * x * x + a4 * x + a6) % p
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y) % p != rhs:
                continue
            dy = (2 * y + a1 * x + a3) % p
            dx = (a1 * y - (3 * x * x + 2 * a2 * x + a4)) % p
            if dy == 0 and dx == 0:
                D = (a1 * a1 + 4 * (3 * x + a2)) % p
                if D == 0:
                    return 0
                return 1 if legendre(D, p) == 1 else -1
    return a_p_good(a, p)


def a_p(a, p):
    disc, _ = disc_c4(a)
    if p == 2 or disc % p == 0:
        return a_p_bad(a, p)
    return a_p_good(a, p)


def a_n_table(a, nmax):
    disc, _ = disc_c4(a)
    an = [0] * (nmax + 1)
    an[1] = 1
    ap = {}
    for p in primes_upto(nmax):
        ap[p] = a_p(a, p)
        # prime powers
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
    # multiplicative assembly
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


def special_value(an, N, w):
    s = mp.mpf(0)
    c = 2 * mp.pi / mp.sqrt(N)
    for n in range(1, len(an)):
        if an[n] == 0:
            continue
        if w == +1:
            s += mp.mpf(an[n]) / n * mp.e ** (-c * n)
        else:
            s += mp.mpf(an[n]) / n * mp.e1(c * n)
    return 2 * s


def main():
    print("E1 special values and Nagao sums -- NUMERICAL evidence only")
    print("BSD is OPEN; this reproduces known values, it is not progress on BSD.\n")
    for name, cur in CURVES.items():
        a, N, w = cur["a"], cur["N"], cur["w"]
        nmax = 4000
        an, ap = a_n_table(a, nmax)
        print(f"== {name}  a={a} N={N} w={w:+d} known rank {cur['rank']}")
        print("a_p (p<=23):", {p: ap[p] for p in primes_upto(23)})
        # Hasse bound check
        disc, _ = disc_c4(a)
        bad = [p for p in primes_upto(200) if abs(ap[p]) > 2 * math.sqrt(p) and disc % p != 0]
        print("Hasse violations (good p<=200):", bad)
        val = special_value(an, N, w)
        label = "L(E,1)" if w == +1 else "L'(E,1)"
        print(f"{label} = {mp.nstr(val, 15)}")
        for X in (100, 300, 800, 1200):
            S = sum(ap[p] * math.log(p) / p for p in primes_upto(X))
            print(f"  S({X}) = {S:+.3f}   S/logX = {S / math.log(X):+.3f}")
        print()
    print("Golden Eye reference values: L(11a1,1)=0.253841860532, L'(37a1,1)=0.305999773834")
    print("Golden Eye Nagao S(800): 11a1 +0.776, 37a1 -6.450 (S/logX +0.12 / -0.96)")


if __name__ == "__main__":
    main()
