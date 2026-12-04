#!/usr/bin/env python3
"""Gaussian/window class cancellation family scan (2026-12-04).

EVIDENCE ONLY: every number printed by this script is numerical evidence,
not a proof.  For each bump radius a in the scan family it reproduces the
quadrature-anchor shape

    sum_gamma hhat(gamma)
        = hhat(i/2) + hhat(-i/2) + (1/(2*pi)) * int hhat(t) * rho_bar(t) dt

for the even bump h supported in (-a, a), a < log 2, with
hhat(t) = int h(x) * exp(i t x) dx and
rho_bar(t) = Re psi(1/4 + i t/2) - log(pi),
and decomposes the archimedean integral into the negative-rho_bar stretch
|t| < t0 and the arch_far stretch |t| > t0.  The deliverable table is
pole + arch_neg versus radius: the cancellation between the pole pair and
the negative-rho_bar stretch, tracked across the window family.

Pole-killed pairs: for each a, h_pk = bump_a - c * bump_b with
c = pole_moment(a) / pole_moment(b), so the pole pair of h_pk vanishes.
Second radius b = 0.45, except b = a - 0.23 when a <= 0.45.
Pole-killed rows are derived by exact linearity of every component
(zero_sum, pole, arch_neg, arch_far) from the component bump rows.

Zeros: mpmath.zetazero(n), n = 1..600 (positive ordinates, both signs
summed).  Precision: mpmath dps = 30.  Archimedean truncation T = 1200.
Transform machinery identical to gaussian_window_bench_scaling.py
(single-panel GL-220 for |t| <= 500, composite 512-panel 12-point GL
for |t| > 500).
"""

import time
from pathlib import Path

import mpmath as mp

mp.mp.dps = 30

N_POS = 600
GL_N = 220
T_ARCH = mp.mpf("1200")
RADII = [mp.mpf(s) for s in
         ("0.30", "0.35", "0.40", "0.45", "0.50", "0.55", "0.60", "0.65", "0.68")]

LOG_PATH = Path(__file__).with_name("gaussian_window_family_scan.log")
_lines = []


def emit(s=""):
    _lines.append(s)
    print(s, flush=True)
    LOG_PATH.write_text("\n".join(_lines) + "\n")


def legendre_p_dp(n, x):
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
        return mp.fsum(w * h * mp.cosh(x / 2)
                       for w, h, x in zip(self.ws, self.hs, self.xs))


def rho_bar(t):
    return mp.re(mp.digamma(mp.mpf("0.25") + mp.mpf("0.5") * 1j * t)) - mp.log(mp.pi)


def analyse(bt, zeros, t0):
    zero_sum = 2 * mp.fsum(bt.hhat(g) for g in zeros)
    arch_neg = (1 / mp.pi) * mp.quad(lambda t: bt.hhat(t) * rho_bar(t), [0, t0])
    arch_far = (1 / mp.pi) * mp.quad(
        lambda t: bt.hhat(t) * rho_bar(t),
        [t0, 50, 100, 200, 400, 800, T_ARCH],
    )
    pole_pair = 2 * bt.pole_moment()
    rhs = pole_pair + arch_neg + arch_far
    return {
        "zero_sum": zero_sum,
        "pole": pole_pair,
        "arch_neg": arch_neg,
        "arch_far": arch_far,
        "rhs": rhs,
        "residual": zero_sum - rhs,
        "pole_plus_arch_neg": pole_pair + arch_neg,
    }


def fmt(x):
    return mp.nstr(x, 18)


def second_radius(a):
    if a <= mp.mpf("0.45"):
        return a - mp.mpf("0.23")
    return mp.mpf("0.45")


def main():
    start = time.time()
    emit("Gaussian/window class cancellation family scan — radii 0.30..0.68, N=600, T=1200")
    emit("EVIDENCE ONLY: numeric values, not proof.")
    emit(f"mpmath version: {mp.__version__}; dps = {mp.mp.dps}")
    emit(f"zeros source: mpmath.zetazero(n), n = 1..{N_POS} (positive ordinates; both signs summed)")
    emit(f"Gauss-Legendre nodes per radius: {GL_N}; archimedean truncation T = {T_ARCH}")
    emit("pole-killed second radius: b = 0.45, except b = a - 0.23 when a <= 0.45")
    emit("pole-killed rows derived by exact linearity from component bump rows")

    t0 = mp.findroot(rho_bar, mp.mpf("6.29"))
    emit(f"rho_bar(0) = {fmt(rho_bar(0))}")
    emit(f"t0 (rho_bar root) = {fmt(t0)}")

    zeros = [mp.im(mp.zetazero(n)) for n in range(1, N_POS + 1)]
    emit(f"gamma_1 = {fmt(zeros[0])}; gamma_{N_POS} = {fmt(zeros[-1])}")

    transforms = {}
    rows = {}

    def get_row(a):
        key = mp.nstr(a, 5)
        if key not in rows:
            bt = BumpTransform(a)
            transforms[key] = bt
            rows[key] = analyse(bt, zeros, t0)
        return rows[key]

    table = []
    for a in RADII:
        b = second_radius(a)
        ra = get_row(a)
        rb = get_row(b)
        c = transforms[mp.nstr(a, 5)].pole_moment() / transforms[mp.nstr(b, 5)].pole_moment()
        pk = {k: ra[k] - c * rb[k] for k in
              ("zero_sum", "pole", "arch_neg", "arch_far", "rhs")}
        pk["residual"] = pk["zero_sum"] - pk["rhs"]
        pk["pole_plus_arch_neg"] = pk["pole"] + pk["arch_neg"]

        emit("")
        emit(f"[a = {fmt(a)}] raw bump")
        emit(f"  zero_sum (both signs) = {fmt(ra['zero_sum'])}")
        emit(f"  pole pair             = {fmt(ra['pole'])}")
        emit(f"  arch_neg |t|<t0       = {fmt(ra['arch_neg'])}")
        emit(f"  arch_far |t|>t0       = {fmt(ra['arch_far'])}")
        emit(f"  residual zero-rhs     = {fmt(ra['residual'])}")
        emit(f"  pole + arch_neg       = {fmt(ra['pole_plus_arch_neg'])}")
        emit(f"[a = {fmt(a)}, b = {fmt(b)}, c = {fmt(c)}] pole-killed pair")
        emit(f"  zero_sum (both signs) = {fmt(pk['zero_sum'])}")
        emit(f"  pole pair             = {fmt(pk['pole'])}")
        emit(f"  arch_neg |t|<t0       = {fmt(pk['arch_neg'])}")
        emit(f"  arch_far |t|>t0       = {fmt(pk['arch_far'])}")
        emit(f"  residual zero-rhs     = {fmt(pk['residual'])}")
        emit(f"  pole + arch_neg       = {fmt(pk['pole_plus_arch_neg'])}")
        emit(f"  elapsed seconds       = {time.time() - start:.2f}")
        table.append((a, b, c, ra, pk))

    emit("")
    emit("TABLE: pole + arch_neg vs radius (raw bump), with pole-killed comparison")
    emit("a | b | c | raw pole | raw arch_neg | raw pole+arch_neg | raw arch_far | raw residual | pk arch_neg | pk arch_far | pk residual")
    for a, b, c, ra, pk in table:
        emit(" | ".join([
            fmt(a), fmt(b), fmt(c),
            fmt(ra["pole"]), fmt(ra["arch_neg"]), fmt(ra["pole_plus_arch_neg"]),
            fmt(ra["arch_far"]), fmt(ra["residual"]),
            fmt(pk["arch_neg"]), fmt(pk["arch_far"]), fmt(pk["residual"]),
        ]))

    emit("")
    emit(f"runtime seconds = {time.time() - start:.2f}")
    emit("Labels: window-family pole/negative-rho_bar cancellation scan; evidence only, not proof.")
    print(f"log written: {LOG_PATH}")


if __name__ == "__main__":
    main()
