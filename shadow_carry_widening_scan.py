#!/usr/bin/env python3
"""Seam-carry widening scan for the shadow/prime phase test.

NUMERICAL EVIDENCE ONLY.

For pole-killed even windows F supported in (-a,a), the autocorrelation
g(v)=int F(u)F(u-v)du is supported in (-2a,2a).  The prime term is

    Prime(F) = 2 * sum_{log n < 2a} Lambda(n)/sqrt(n) * g(log n),

over prime powers n.  Widening a adds one seam at a time:
n=2,3 for a<log4/2; then 4; then 5; then 7; then 8; then 9.

Frequency dual:
    Prime(F) = (1/pi) int_0^infty |Fhat(t)|^2 p_a(t) dt,
    p_a(t) = sum_{log n<2a} 2 Lambda(n)/sqrt(n) cos(t log n),
and with S_a(t)=-(1/pi) sum Lambda(n)/(sqrt(n) log n) sin(t log n),
-2 S_a'(t)=p_a(t)/pi.  The scan compares Prime(F) with the zero-counting
wiggle zero_sum-Arch (pole killed).  Residual wiggle+Prime should stay at
grid level if the carry ledger composes seam by seam.
"""

import time
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.special import digamma

mp.mp.dps = 30
LOG_PATH = Path(__file__).with_name("shadow_carry_widening_scan.log")
_lines = []


def emit(s=""):
    _lines.append(s)
    print(s, flush=True)
    LOG_PATH.write_text("\n".join(_lines) + "\n")


def bump(u, a):
    x = u / a
    out = np.zeros_like(u)
    m = np.abs(x) < 1
    out[m] = np.exp(-1.0 / (1.0 - x[m] ** 2))
    return out


def fhat_values(F, u, ts):
    du = u[1] - u[0]
    vals = []
    for i in range(0, len(ts), 1000):
        chunk = ts[i:i + 1000]
        vals.append(np.cos(np.outer(chunk, u)) @ (F * du))
    return np.concatenate(vals)


def rho_bar(t):
    return np.real(digamma(0.25 + 0.5j * t)) - np.log(np.pi)


def prime_powers(limit):
    """(n, Lambda(n)) for prime powers n<=limit."""
    out = []
    n = 2
    while n <= limit:
        # factor n; prime power iff one distinct prime
        m, primes = n, {}
        d = 2
        while d * d <= m:
            while m % d == 0:
                primes[d] = primes.get(d, 0) + 1
                m //= d
            d += 1 if d == 2 else 2
        if m > 1:
            primes[m] = primes.get(m, 0) + 1
        if len(primes) == 1:
            p = next(iter(primes))
            out.append((n, np.log(p)))
        n += 1
    return out


def main():
    start = time.time()
    emit("Seam-carry widening scan: prime powers enter one seam at a time")
    emit("NUMERICAL EVIDENCE ONLY: not a proof; no banked claims.")
    emit("Pole-killed windows F=bump_a-c*bump_0.45; zeros: first 300 mpmath.zetazero")

    zeros = np.array([float(mp.im(mp.zetazero(n))) for n in range(1, 301)])
    t = np.arange(0.0, 600.05, 0.05)
    w = rho_bar(t)
    pp_all = prime_powers(32)

    radii = [0.60, 0.68, 0.72, 0.82, 0.99, 1.05, 1.12]
    for a in radii:
        u = np.linspace(-a, a, 2401)
        Fa = bump(u, a)
        Fb = bump(u, 0.45)
        c = np.trapz(Fa * np.cosh(u / 2), u) / np.trapz(Fb * np.cosh(u / 2), u)
        F = Fa - c * Fb
        pole_moment = np.trapz(F * np.cosh(u / 2), u)

        def g_of(v):
            return np.trapz(F * np.interp(u - v, u, F, left=0.0, right=0.0), u)

        terms = [(n, lam) for n, lam in pp_all if np.log(n) < 2 * a]
        prime_g = sum(2 * lam / np.sqrt(n) * g_of(np.log(n)) for n, lam in terms)

        fh = fhat_values(F, u, t)
        arch = np.trapz(fh ** 2 * w, t) / np.pi
        p = sum(2 * lam / np.sqrt(n) * np.cos(t * np.log(n)) for n, lam in terms)
        prime_freq = np.trapz(fh ** 2 * p, t) / np.pi
        sprime = -sum(lam / np.sqrt(n) * np.cos(t * np.log(n)) for n, lam in terms) / np.pi
        prime_s = -2 * np.trapz(fh ** 2 * sprime, t)

        fhz = fhat_values(F, u, zeros)
        zero_sum = 2 * np.sum(fhz ** 2)
        wiggle = zero_sum - arch

        emit("")
        emit(f"[a={a:.2f}] seams n={[n for n,_ in terms]}")
        emit(f"  pole moment = {pole_moment:.18g}")
        emit(f"  Prime by g(log n) = {prime_g:.18g}")
        emit(f"  Prime by p_a(t) = {prime_freq:.18g}")
        emit(f"  Prime by -2 int |Fhat|^2 S_a' = {prime_s:.18g}")
        emit(f"  Arch = {arch:.18g}; zero_sum = {zero_sum:.18g}")
        emit(f"  wiggle+Prime residual = {wiggle + prime_g:.18g}")
        emit(f"  point-vs-frequency diff = {abs(prime_g-prime_freq):.18g}")

    emit("")
    emit(f"runtime seconds = {time.time()-start:.2f}")
    emit("Reading: residual stays grid-level as seams enter iff the S(t) carry ledger composes.")


if __name__ == "__main__":
    main()
