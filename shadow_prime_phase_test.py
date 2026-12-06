#!/usr/bin/env python3
"""Heart time-delay duality test on the window-class prime term.

NUMERICAL EVIDENCE ONLY.

Question: after Heart's identification rho_bar(t) = -d/dt arg S_inf(1/2+it),
the archimedean part of e_corr is celestial shadow data.  What remains on
Touchstone's pole-killed window class is

    Prime(F) = sqrt(2) log 2 * g(log 2) + (2 log 3/sqrt(3)) * g(log 3),

where g(v) = int F(u) F(u-v) du.  This script type-checks that remainder.

Fourier dual: g(v) = (1/pi) int_0^infty |Fhat(t)|^2 cos(tv) dt, so

    Prime(F) = (1/pi) int_0^infty |Fhat(t)|^2 p(t) dt,
    p(t) = sqrt(2) log 2 cos(t log 2) + (2 log 3/sqrt(3)) cos(t log 3).

The truncated zeta-argument wiggle
    S_23(t) = -(1/pi) [ 2^(-1/2) sin(t log 2) + 3^(-1/2) sin(t log 3) ]
satisfies -2 S_23'(t) = p(t)/pi, hence Prime(F) is the derivative-of-phase
functional for S_23, not a positive density.  The script also compares
Prime(F) with the zero-counting wiggle zero_sum - Arch (pole killed), and
fits p(t) by shadow-phase harmonics {1, cos(2theta), sin(2theta)} as a
cheap falsifier for "prime term = boundary values of the shadow phase".
"""

import time
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.special import digamma, loggamma

mp.mp.dps = 30

LOG_PATH = Path(__file__).with_name("shadow_prime_phase_test.log")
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


def theta(t):
    return np.imag(loggamma(0.25 + 0.5j * t)) - 0.5 * t * np.log(np.pi)


def main():
    start = time.time()
    emit("Heart time-delay duality test on the window-class prime term")
    emit("NUMERICAL EVIDENCE ONLY: not a proof; no banked claims.")
    emit("Window: pole-killed F = bump_a - c*bump_b, a=0.68, b=0.45")

    a, b = 0.68, 0.45
    u = np.linspace(-a, a, 2401)
    du = u[1] - u[0]
    Fa = bump(u, a)
    Fb = bump(u, b)
    ma = np.trapz(Fa * np.cosh(u / 2), u)
    mb = np.trapz(Fb * np.cosh(u / 2), u)
    c = ma / mb
    F = Fa - c * Fb
    pole_moment = np.trapz(F * np.cosh(u / 2), u)
    emit(f"pole-killed coefficient c = {c:.18g}")
    emit(f"pole moment int F cosh(u/2) = {pole_moment:.18g}")

    def g_of(v):
        # g(v)=int F(u)F(u-v)du; F supported in [-a,a], grid interpolation.
        Fshift = np.interp(u - v, u, F, left=0.0, right=0.0)
        return np.trapz(F * Fshift, u)

    g2 = g_of(np.log(2))
    g3 = g_of(np.log(3))
    prime_g = np.sqrt(2) * np.log(2) * g2 + (2 * np.log(3) / np.sqrt(3)) * g3
    emit(f"g(log 2) = {g2:.18g}")
    emit(f"g(log 3) = {g3:.18g}")
    emit(f"Prime(F) by point evaluations = {prime_g:.18g}")

    T = 600.0
    t = np.arange(0.0, T + 0.05, 0.05)
    fh = fhat_values(F, u, t)
    w = rho_bar(t)
    p = np.sqrt(2) * np.log(2) * np.cos(t * np.log(2)) + (2 * np.log(3) / np.sqrt(3)) * np.cos(t * np.log(3))
    arch = np.trapz(fh ** 2 * w, t) / np.pi
    prime_freq = np.trapz(fh ** 2 * p, t) / np.pi

    # S_23'(t) = -(1/pi)[2^-1/2 log2 cos(t log2)+3^-1/2 log3 cos(t log3)]
    s23prime = -(np.log(2) / np.sqrt(2) * np.cos(t * np.log(2)) + np.log(3) / np.sqrt(3) * np.cos(t * np.log(3))) / np.pi
    prime_s23 = -2 * np.trapz(fh ** 2 * s23prime, t)

    emit(f"Arch(F) time-delay pairing = {arch:.18g}")
    emit(f"Prime(F) by frequency weight p(t) = {prime_freq:.18g}")
    emit(f"Prime(F) by -2 int |Fhat|^2 S_23'(t) = {prime_s23:.18g}")
    emit(f"point-vs-frequency diff = {abs(prime_g-prime_freq):.18g}")
    emit(f"frequency-vs-S23 diff = {abs(prime_freq-prime_s23):.18g}")

    zeros = np.array([float(mp.im(mp.zetazero(n))) for n in range(1, 301)])
    fhz = fhat_values(F, u, zeros)
    zero_sum = 2 * np.sum(fhz ** 2)
    wiggle = zero_sum - arch
    emit(f"zero_sum both signs, first 300 zeros = {zero_sum:.18g}")
    emit(f"zero-counting wiggle zero_sum-Arch = {wiggle:.18g}")
    emit(f"wiggle + Prime(F) (should be residual) = {wiggle + prime_g:.18g}")

    # Cheap falsifier: can p(t) be shadow-phase boundary data?
    # Fit p(t) by {1, cos(2theta), sin(2theta)} with |Fhat|^2 weights.
    th = theta(t)
    X = np.column_stack([np.ones_like(t), np.cos(2 * th), np.sin(2 * th)])
    W = fh ** 2
    Xw = X * np.sqrt(W)[:, None]
    yw = p * np.sqrt(W)
    coef, *_ = np.linalg.lstsq(Xw, yw, rcond=None)
    fit = X @ coef
    rel = np.sqrt(np.trapz(W * (p - fit) ** 2, t) / np.trapz(W * p ** 2, t))
    emit(f"shadow-harmonic fit coef [1, cos2theta, sin2theta] = {coef}")
    emit(f"shadow-harmonic weighted relative residual = {rel:.18g}")

    emit(f"runtime seconds = {time.time()-start:.2f}")
    emit("Reading: Prime(F) is the S(t) phase-wiggle functional (truncated to p=2,3 by support),")
    emit("not shadow-phase boundary data; Heart's time delay carries Arch, zeros are theta/pi+1+S cancellations.")


if __name__ == "__main__":
    main()
