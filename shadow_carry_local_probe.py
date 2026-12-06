#!/usr/bin/env python3
"""Local probe: prime carry as S'(t) data vs shadow phase velocity.

NUMERICAL EVIDENCE ONLY: not a proof; no banked claims.

For pole-killed modulated windows F_T supported in (-0.68,0.68) with
|Fhat|^2 concentrated near a chosen T>0, the diagonal Weil form is

    zero_sum(F) = Arch(F) - Prime(F)      (pole killed),

    Arch(F)  = (1/pi) int_0^infty |Fhat(t)|^2 w(t) dt,
    Prime(F) = (1/pi) int_0^infty |Fhat(t)|^2 p(t) dt,

where w(t)=rho_bar(t)=Re psi(1/4+it/2)-log(pi) is the shadow time-delay
weight and, for support radius 0.68<log(2) (autocorrelation support <log 4),

    p(t) = sqrt(2) log 2 cos(t log 2) + (2 log 3/sqrt(3)) cos(t log 3).

The truncated zeta-argument wiggle is

    S_23(t) = -(1/pi)[ 2^(-1/2) sin(t log 2) + 3^(-1/2) sin(t log 3) ],

so S_23'(t) = -p(t)/(2pi), i.e. p(t) = -2pi S_23'(t).  With
M_F=(1/pi) int_0^infty |Fhat|^2 dt = ||F||_2^2, a sharply localised probe
has Prime(F)/M_F ~= p(T) = -2pi S_23'(T), while Arch(F)/M_F ~= w(T).
A shadow-only local weight would make Prime(F)/M_F track w(T) with a fixed
sign/proportionality across T.  The scan reports the local ratios and the
explicit-formula residual zero_sum-Arch+Prime.
"""

import time
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.special import digamma

mp.mp.dps = 30
LOG_PATH = Path(__file__).with_name("shadow_carry_local_probe.log")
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


def p_weight(t):
    return (np.sqrt(2) * np.log(2) * np.cos(t * np.log(2))
            + (2 * np.log(3) / np.sqrt(3)) * np.cos(t * np.log(3)))


def s23_prime(t):
    # S_23'(t) = -(1/pi)[log2/sqrt2 cos(t log2) + log3/sqrt3 cos(t log3)]
    return -(np.log(2) / np.sqrt(2) * np.cos(t * np.log(2))
             + np.log(3) / np.sqrt(3) * np.cos(t * np.log(3))) / np.pi


def modulated_window(u, T):
    """Pole-killed modulated window, L2-normalised.

    Basis: bump_r(u) cos(Tu) for r in radii.  Coefficient of r=0.68 is 1;
    the remaining coefficients are the least-norm correction killing the
    pole moment int F(u) cosh(u/2) du.
    """
    radii = [0.68, 0.60, 0.50, 0.40]
    basis = [bump(u, r) * np.cos(T * u) for r in radii]
    moments = np.array([np.trapz(B * np.cosh(u / 2), u) for B in basis])
    alpha = np.zeros(len(radii))
    alpha[0] = 1.0
    denom = np.sum(moments[1:] ** 2)
    alpha[1:] = -moments[0] * moments[1:] / denom
    F = sum(a * B for a, B in zip(alpha, basis))
    F = F / np.sqrt(np.trapz(F * F, u))
    pole_moment = np.trapz(F * np.cosh(u / 2), u)
    return F, alpha, pole_moment


def main():
    start = time.time()
    emit("Local seam-carry probe: Prime(F) as S'(t) data vs shadow weight w(t)")
    emit("NUMERICAL EVIDENCE ONLY: not a proof; no banked claims.")
    emit("Windows: pole-killed modulated bumps, support radius 0.68, L2-normalised")
    emit("Zeros: first 250 mpmath.zetazero ordinates; zero_sum counts both signs")

    zeros = np.array([float(mp.im(mp.zetazero(n))) for n in range(1, 251)])
    emit(f"gamma_1 = {zeros[0]:.18g}; gamma_250 = {zeros[-1]:.18g}")

    u = np.linspace(-0.68, 0.68, 3201)
    t = np.arange(0.0, 220.02, 0.02)
    w = rho_bar(t)
    p = p_weight(t)
    sp = s23_prime(t)

    def g_of(F, v):
        return np.trapz(F * np.interp(u - v, u, F, left=0.0, right=0.0), u)

    T_values = [8.0, 11.0, float(zeros[0]), 17.0, 20.0, 25.0, 30.0]
    ratios = []
    arch_ratios = []
    for T in T_values:
        F, alpha, pole_moment = modulated_window(u, T)
        fh = fhat_values(F, u, t)
        mass = fh ** 2 / np.pi
        M = np.trapz(mass, t)
        arch = np.trapz(mass * w, t)
        prime_freq = np.trapz(mass * p, t)
        prime_s = -2 * np.trapz(fh ** 2 * sp, t)
        prime_g = (np.sqrt(2) * np.log(2) * g_of(F, np.log(2))
                   + (2 * np.log(3) / np.sqrt(3)) * g_of(F, np.log(3)))

        fhz = fhat_values(F, u, zeros)
        zero_sum = 2 * np.sum(fhz ** 2)
        residual = zero_sum - arch + prime_g

        q = mass / M
        t_eff = np.trapz(q * t, t)
        width = np.sqrt(np.trapz(q * (t - t_eff) ** 2, t))
        lo, hi = max(0.0, T - 3), T + 3
        mask = (t >= lo) & (t <= hi)
        mass_window = np.trapz(q[mask], t[mask])

        prime_density = prime_g / M
        arch_density = arch / M
        p_T = float(p_weight(np.array([T]))[0])
        w_T = float(rho_bar(np.array([T]))[0])
        sp_T = float(s23_prime(np.array([T]))[0])
        ratio_prime_shadow = prime_density / w_T
        ratio_prime_arch = prime_density / arch_density
        ratios.append(ratio_prime_shadow)
        arch_ratios.append(ratio_prime_arch)

        emit("")
        emit(f"[T={T:.18g}] alpha={np.array2string(alpha, precision=6)}")
        emit(f"  pole moment = {pole_moment:.18g}; M_F = {M:.18g}")
        emit(f"  concentration: mass in [T-3,T+3] = {mass_window:.18g}; T_eff = {t_eff:.18g}; width = {width:.18g}")
        emit(f"  Prime(F) = {prime_g:.18g}; Prime_freq = {prime_freq:.18g}; Prime_S = {prime_s:.18g}")
        emit(f"  Arch(F) = {arch:.18g}; zero_sum = {zero_sum:.18g}; residual zero-Arch+Prime = {residual:.18g}")
        emit(f"  prime_density Prime/M = {prime_density:.18g}; arch_density Arch/M = {arch_density:.18g}")
        emit(f"  p(T) = {p_T:.18g}; -2pi S23'(T) = {-2*np.pi*sp_T:.18g}; w(T) = {w_T:.18g}")
        emit(f"  prime_density/p(T) = {prime_density/p_T:.18g}; prime_density/w(T) = {ratio_prime_shadow:.18g}; p(T)/w(T) = {p_T/w_T:.18g}")
        emit(f"  prime_density/arch_density = {ratio_prime_arch:.18g}; arch_density/w(T) = {arch_density/w_T:.18g}")
        emit(f"  point-vs-frequency diff = {abs(prime_g-prime_freq):.18g}; frequency-vs-S diff = {abs(prime_freq-prime_s):.18g}")

    emit("")
    emit(f"prime_density/w(T) across scan: min = {min(ratios):.18g}; max = {max(ratios):.18g}")
    emit(f"prime_density/arch_density across scan: min = {min(arch_ratios):.18g}; max = {max(arch_ratios):.18g}")
    emit("Shadow-only local weight would keep these ratios one-signed/fixed; sign changes falsify it.")
    emit(f"runtime seconds = {time.time()-start:.2f}")
    emit("Reading: finite width attenuates point values, so Prime/M is the kernel average of p(t)=-2pi S_23'(t);")
    emit("that average is not a fixed/sign-definite multiple of the shadow density Arch/M or w(T).")


if __name__ == "__main__":
    main()
