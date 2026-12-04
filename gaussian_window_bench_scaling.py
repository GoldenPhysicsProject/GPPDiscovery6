#!/usr/bin/env python3
"""Gaussian/window two-sided numeric bench, scaling run (2026-12-04).

EVIDENCE ONLY: every number printed by this script is numerical evidence,
not a proof.  It reproduces the quadrature-anchor shape

    sum_gamma hhat(gamma)
        = hhat(i/2) + hhat(-i/2) + (1/(2*pi)) * int hhat(t) * rho_bar(t) dt

for even window functions h supported in (-log 2, log 2), with
hhat(t) = int h(x) * exp(i t x) dx and
rho_bar(t) = Re psi(1/4 + i t/2) - log(pi).
The zero sum runs over both signs of gamma, i.e. twice the positive sum
for the even transforms used here.  It then decomposes the archimedean
integral into the negative-rho_bar stretch |t| < t0 and the arch_far
stretch |t| > t0, for (a) a raw bump and (b) a pole-killed two-bump
combination whose pole moment int h(x) cosh(x/2) dx vanishes.

Zeros: mpmath.zetazero(n), n = 1..N_POS (positive ordinates).
Precision: mpmath dps = 30 throughout.
"""

import time
from pathlib import Path

import mpmath as mp

mp.mp.dps = 30

N_POS = 600          # positive zeta zeros used
GL_N = 220           # Gauss-Legendre nodes per bump radius
A_RAW = mp.mpf("0.68")   # raw bump radius (< log 2)
B_PK = mp.mpf("0.45")    # second radius for the pole-killed combination
T_ARCH = mp.mpf("1200")  # archimedean integral truncation


def legendre_p_dp(n, x):
    """Legendre P_n(x) and P_n'(x) by recurrence (mpmath)."""
    if n == 0:
        return mp.mpf(1), mp.mpf(0)
    p0, p1 = mp.mpf(1), x
    if n == 1:
        return p1, mp.mpf(1)
    for k in range(2, n + 1):
        p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
    dp = n * (x * p1 - p0) / (x * x - 1)
    return p1, dp


def gauss_legendre(n):
    """n-point Gauss-Legendre nodes/weights on [-1, 1] (mpmath Newton)."""
    nodes, weights = [], []
    for i in range(1, n // 2 + 1):
        x = mp.cos(mp.pi * (i - mp.mpf("0.25")) / (n + mp.mpf("0.5")))
        for _ in range(100):
            p, dp = legendre_p_dp(n, x)
            dx = p / dp
            x -= dx
            if abs(dx) < mp.mpf("1e-35"):
                break
        _, dp = legendre_p_dp(n, x)
        w = 2 / ((1 - x * x) * dp * dp)
        nodes += [-x, x]
        weights += [w, w]
    return nodes, weights


def bump(x, a):
    u = x / a
    if abs(u) >= 1:
        return mp.mpf(0)
    return mp.e ** (-1 / (1 - u * u))


class BumpTransform:
    """hhat(t) for one even bump of radius a, via GL quadrature."""

    def __init__(self, a):
        self.a = a
        nodes, weights = gauss_legendre(GL_N)
        self.xs = [a * z for z in nodes]
        self.ws = [a * w for w in weights]
        self.hs = [bump(x, a) for x in self.xs]
        # Composite 12-point GL grid for high frequencies: the single-panel
        # GL_N rule aliases for |t| >~ 500 (checked against mp.quad), while
        # the true transform there is ~1e-13. 512 panels keep the phase
        # change per panel below ~3.2 rad at |t| = 1200.
        cn, cw = gauss_legendre(12)
        panels = 512
        self.cxs, self.cws, self.chs = [], [], []
        width = 2 * a / panels
        for i in range(panels):
            lo = -a + i * width
            mid = lo + width / 2
            for z, w in zip(cn, cw):
                x = mid + (width / 2) * z
                self.cxs.append(x)
                self.cws.append((width / 2) * w)
                self.chs.append(bump(x, a))

    def hhat(self, t):
        if abs(t) <= 500:
            return mp.fsum(w * h * mp.cos(t * x)
                           for w, h, x in zip(self.ws, self.hs, self.xs))
        return mp.fsum(w * h * mp.cos(t * x)
                       for w, h, x in zip(self.cws, self.chs, self.cxs))

    def pole_moment(self):
        """int h(x) cosh(x/2) dx; pole pair = 2 * this for even h."""
        return mp.fsum(w * h * mp.cosh(x / 2)
                       for w, h, x in zip(self.ws, self.hs, self.xs))


def rho_bar(t):
    return mp.re(mp.digamma(mp.mpf("0.25") + mp.mpf("0.5") * 1j * t)) - mp.log(mp.pi)


def analyse(name, hhat, pole_pair, zeros, t0):
    zero_sum = 2 * mp.fsum(hhat(g) for g in zeros)
    arch_neg = (1 / mp.pi) * mp.quad(lambda t: hhat(t) * rho_bar(t), [0, t0])
    arch_far = (1 / mp.pi) * mp.quad(
        lambda t: hhat(t) * rho_bar(t),
        [t0, 50, 100, 200, 400, 800, T_ARCH],
    )
    rhs = pole_pair + arch_neg + arch_far
    return {
        "name": name,
        "zero_sum": zero_sum,
        "pole": pole_pair,
        "arch_neg": arch_neg,
        "arch_far": arch_far,
        "rhs": rhs,
        "residual": zero_sum - rhs,
    }


def fmt(x):
    return mp.nstr(x, 18)


def main():
    start = time.time()
    lines = []

    def emit(s=""):
        lines.append(s)
        print(s)

    emit("Gaussian/window two-sided numeric bench — scaling run N=600, T=1200")
    emit("EVIDENCE ONLY: numeric values, not proof.")
    emit(f"mpmath version: {mp.__version__}; dps = {mp.mp.dps}")
    emit(f"zeros source: mpmath.zetazero(n), n = 1..{N_POS} (positive ordinates; both signs summed)")
    emit(f"Gauss-Legendre nodes per radius: {GL_N}; archimedean truncation T = {T_ARCH}")
    emit(f"log 2 = {fmt(mp.log(2))}; raw bump radius a = {A_RAW}; pole-killed second radius b = {B_PK}")

    t0 = mp.findroot(rho_bar, mp.mpf("6.29"))
    emit(f"rho_bar(0) = {fmt(rho_bar(0))}")
    emit(f"t0 (rho_bar root) = {fmt(t0)}")

    zeros = [mp.im(mp.zetazero(n)) for n in range(1, N_POS + 1)]
    emit(f"gamma_1 = {fmt(zeros[0])}; gamma_{N_POS} = {fmt(zeros[-1])}")

    raw = BumpTransform(A_RAW)
    raw_result = analyse("raw bump", raw.hhat, 2 * raw.pole_moment(), zeros, t0)

    other = BumpTransform(B_PK)
    c = raw.pole_moment() / other.pole_moment()
    pk_hhat = lambda t: raw.hhat(t) - c * other.hhat(t)
    pk_pole = 2 * (raw.pole_moment() - c * other.pole_moment())
    pk_result = analyse("pole-killed combo", pk_hhat, pk_pole, zeros, t0)

    for r in (raw_result, pk_result):
        emit("")
        emit(f"[{r['name']}]")
        emit(f"  zero_sum (both signs) = {fmt(r['zero_sum'])}")
        emit(f"  pole pair             = {fmt(r['pole'])}")
        emit(f"  arch_neg |t|<t0       = {fmt(r['arch_neg'])}")
        emit(f"  arch_far |t|>t0       = {fmt(r['arch_far'])}")
        emit(f"  rhs                   = {fmt(r['rhs'])}")
        emit(f"  residual zero-rhs     = {fmt(r['residual'])}")
        emit(f"  pole + arch_neg       = {fmt(r['pole'] + r['arch_neg'])}")

    emit("")
    emit(f"pole-killed coefficient c = {fmt(c)} (h_pk = bump_a - c * bump_b)")
    emit(f"runtime seconds = {time.time() - start:.2f}")
    emit("Labels: quadrature-anchor reproduction and pole/negative-rho_bar decomposition; evidence only, not proof.")

    log_path = Path(__file__).with_name("gaussian_window_bench_scaling.log")
    log_path.write_text("\n".join(lines) + "\n")
    print(f"log written: {log_path}")


if __name__ == "__main__":
    main()
