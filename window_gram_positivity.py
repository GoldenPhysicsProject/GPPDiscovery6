#!/usr/bin/env python3
"""Window-class Gram positivity test: pole + arch_neg as a quadratic form.

NUMERICAL EVIDENCE ONLY.  Extends the 2026-12-04 family scan (linear
functional L(h) = pole_pair(h) + arch_neg(h) on single even bumps) to
multi-point window configurations.  For basis windows phi_i (even bumps,
and even shifted pairs bump(x-x0)+bump(x+x0), all supported inside
(-log 2, log 2)), form the Gram-style matrix

    M_ij = 2 m_i m_j + (1/pi) int_0^t0 phihat_i(t) phihat_j(t) rho_bar(t) dt,

where m_i = int phi_i(x) cosh(x/2) dx = phihat_i(i/2), t0 is the root of
rho_bar(t) = Re psi(1/4 + i t/2) - log(pi), and the first term is the
pole pair of the cross-correlation phi_i (*) phi_j.  For
h = sum_i c_i phi_i, c^T M c = pole_pair(h (*) h) + arch_neg(h (*) h),
so M PSD is exactly positivity of the pole+arch_neg form on the span.
Any negative eigenvalue (cheapest: a 1x1 diagonal, else a 2x2 principal
submatrix) falsifies positivity on that window class.

Transform machinery identical to gaussian_window_family_scan.py
(GL-220 bump transforms, mpmath dps = 30).  The arch_neg Gram integral
uses a fixed composite Gauss-Legendre grid on [0, t0], cross-checked
against mp.quad on the diagonal.  Eigenvalues: numpy float64 on the
mpmath-computed matrix entries.
"""

import itertools
import time
from pathlib import Path

import mpmath as mp
import numpy as np

mp.mp.dps = 30
GL_N = 220
LOG_PATH = Path(__file__).with_name("window_gram_positivity.log")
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


_GL_CACHE = {}


def cached_gl(n):
    if n not in _GL_CACHE:
        _GL_CACHE[n] = gauss_legendre(n)
    return _GL_CACHE[n]


class BumpTransform:
    def __init__(self, a):
        self.a = a
        nodes, weights = cached_gl(GL_N)
        self.xs = [a * z for z in nodes]
        self.ws = [a * w for w in weights]
        self.hs = [bump(x, a) for x in self.xs]

    def hhat(self, t):
        return mp.fsum(w * h * mp.cos(t * x)
                       for w, h, x in zip(self.ws, self.hs, self.xs))

    def pole_moment(self):
        return mp.fsum(w * h * mp.cosh(x / 2)
                       for w, h, x in zip(self.ws, self.hs, self.xs))


def rho_bar(t):
    return mp.re(mp.digamma(mp.mpf("0.25") + mp.mpf("0.5") * 1j * t)) - mp.log(mp.pi)


def fmt(x):
    return mp.nstr(x, 18)


class Window:
    """Even window: bump radius a, centre pair at +-x0 (x0=0: single bump)."""

    def __init__(self, a, x0, bt):
        self.a, self.x0, self.bt = a, x0, bt
        self.label = f"a={mp.nstr(a,4)},x0={mp.nstr(x0,4)}"

    def hhat(self, t):
        base = self.bt.hhat(t)
        if self.x0 == 0:
            return base
        return 2 * mp.cos(t * self.x0) * base

    def pole_moment(self):
        m = self.bt.pole_moment()
        if self.x0 == 0:
            return m
        return 2 * mp.cosh(self.x0 / 2) * m


def build_grid(t0):
    """Composite GL grid on [0, t0]: 160 panels x 12 nodes."""
    cn, cw = gauss_legendre(12)
    panels = 160
    ts, ws, rs = [], [], []
    width = t0 / panels
    for i in range(panels):
        mid = (i + mp.mpf("0.5")) * width
        for z, w in zip(cn, cw):
            t = mid + (width / 2) * z
            ts.append(t)
            ws.append((width / 2) * w)
            rs.append(rho_bar(t))
    return ts, ws, rs


_BASE_HATS = {}


def window_hats(w, ts_np):
    """Float64 transform values on the grid (numpy); mpmath witness in main."""
    key = mp.nstr(w.a, 5)
    if key not in _BASE_HATS:
        xs = np.array([float(x) for x in w.bt.xs])
        wh = np.array([float(wt * h) for wt, h in zip(w.bt.ws, w.bt.hs)])
        _BASE_HATS[key] = np.cos(np.outer(ts_np, xs)) @ wh
    base = _BASE_HATS[key]
    if w.x0 == 0:
        return base
    return 2 * np.cos(ts_np * float(w.x0)) * base


def gram_matrix(windows, ts, ws, rs):
    n = len(windows)
    ts_np = np.array([float(t) for t in ts])
    wr = np.array([float(wt * r) for wt, r in zip(ws, rs)]) / np.pi
    hats = [window_hats(w, ts_np) for w in windows]
    ms = [float(w.pole_moment()) for w in windows]
    H = np.array(hats)
    A = (H * wr) @ H.T
    M = 2 * np.outer(ms, ms) + A
    return M, ms, hats


def analyse_set(name, windows, ts, ws, rs):
    M, ms, _ = gram_matrix(windows, ts, ws, rs)
    evals, evecs = np.linalg.eigh(M)
    emit("")
    emit(f"[{name}] basis size {len(windows)}")
    emit(f"  lambda_min = {evals[0]:.18g}")
    emit(f"  lambda_max = {evals[-1]:.18g}")
    emit(f"  min diagonal M_ii = {min(M[i,i] for i in range(len(windows))):.18g}")
    neg = [e for e in evals if e < 0]
    emit(f"  negative eigenvalues: {len(neg)}" +
         (f" (most negative {min(neg):.18g})" if neg else ""))
    # cheapest falsifier: smallest 2x2 principal-submatrix eigenvalue
    best = None
    for i, j in itertools.combinations(range(len(windows)), 2):
        sub = M[np.ix_([i, j], [i, j])]
        lam = np.linalg.eigvalsh(sub)[0]
        if best is None or lam < best[0]:
            best = (lam, i, j)
    lam, i, j = best
    emit(f"  cheapest 2x2: lambda_min = {lam:.18g} on "
         f"({windows[i].label}) x ({windows[j].label})")
    sub = M[np.ix_([i, j], [i, j])]
    ev, evec = np.linalg.eigh(sub)
    emit(f"    2x2 matrix [[{sub[0,0]:.12g}, {sub[0,1]:.12g}], "
         f"[{sub[1,0]:.12g}, {sub[1,1]:.12g}]], "
         f"min-eigenvector coeffs ({evec[0,0]:.12g}, {evec[1,0]:.12g})")
    if evals[0] < 0:
        v = evecs[:, 0]
        top = sorted(range(len(windows)), key=lambda k: -abs(v[k]))[:4]
        emit("  full-set min-eigenvector largest components: " +
             ", ".join(f"{windows[k].label}: {v[k]:.6g}" for k in top))
    return M, evals


def main():
    start = time.time()
    emit("Window-class Gram positivity: pole + arch_neg quadratic form")
    emit("NUMERICAL EVIDENCE ONLY: not a proof; no banked claims.")
    emit(f"mpmath {mp.__version__}, dps = {mp.mp.dps}; GL nodes per radius {GL_N}")
    t0 = mp.findroot(rho_bar, mp.mpf("6.29"))
    emit(f"t0 = {fmt(t0)}; log 2 = {fmt(mp.log(2))}")
    ts, ws, rs = build_grid(t0)
    emit(f"arch_neg grid: {len(ts)} composite-GL nodes on [0, t0]")

    # validation: linear functional on a=0.68 vs family-scan log values
    bt68 = BumpTransform(mp.mpf("0.68"))
    lin_arch = mp.fsum(wt * bt68.hhat(t) * r for t, wt, r in zip(ts, ws, rs)) / mp.pi
    lin_arch_quad = (1 / mp.pi) * mp.quad(lambda t: bt68.hhat(t) * rho_bar(t), [0, t0])
    emit(f"validation a=0.68: pole pair = {fmt(2 * bt68.pole_moment())} "
         f"(family log 0.609367830995585299)")
    emit(f"validation a=0.68: arch_neg grid = {fmt(lin_arch)}; mp.quad = {fmt(lin_arch_quad)} "
         f"(family log -0.595976017719458277)")
    ts_np = np.array([float(t) for t in ts])
    wr_np = np.array([float(wt * r) for wt, r in zip(ws, rs)]) / np.pi
    w68 = Window(mp.mpf("0.68"), mp.mpf(0), bt68)
    float_arch = float(np.sum(wr_np * window_hats(w68, ts_np)))
    emit(f"validation a=0.68: float64 arch_neg = {float_arch:.18g}; "
         f"float-vs-mpmath diff = {abs(float_arch - float(lin_arch)):.3g}")

    transforms = {}

    def get_bt(a):
        key = mp.nstr(a, 5)
        if key not in transforms:
            transforms[key] = BumpTransform(a)
        return transforms[key]

    # Set 1: centred radii grid
    radii = [mp.mpf("0.30") + mp.mpf("0.02") * k for k in range(20)]
    set1 = [Window(a, mp.mpf(0), get_bt(a)) for a in radii]
    analyse_set("centred radii 0.30..0.68 step 0.02", set1, ts, ws, rs)

    # Set 2: centre grid at fixed radius 0.30
    centres = [mp.mpf("0.02") * k for k in range(20)]
    set2 = [Window(mp.mpf("0.30"), x0, get_bt(mp.mpf("0.30"))) for x0 in centres]
    analyse_set("radius 0.30, centres 0..0.38 step 0.02", set2, ts, ws, rs)

    # Set 3: mixed radii x centres
    set3 = []
    for a in (mp.mpf("0.30"), mp.mpf("0.40"), mp.mpf("0.50"), mp.mpf("0.60")):
        for x0 in (mp.mpf(0), mp.mpf("0.10"), mp.mpf("0.20")):
            if a + x0 < mp.log(2):
                set3.append(Window(a, x0, get_bt(a)))
    analyse_set("mixed radii {0.3,0.4,0.5,0.6} x centres {0,0.1,0.2}", set3, ts, ws, rs)

    # Set 4: two-point scan across radii pairs (cheapest falsifier hunt)
    emit("")
    emit("[two-point radii scan] all pairs from radii grid, lambda_min of 2x2")
    M1, _, _ = gram_matrix(set1, ts, ws, rs)
    worst = None
    for i, j in itertools.combinations(range(len(set1)), 2):
        lam = np.linalg.eigvalsh(M1[np.ix_([i, j], [i, j])])[0]
        if worst is None or lam < worst[0]:
            worst = (lam, i, j)
    emit(f"  worst pair: lambda_min = {worst[0]:.18g} on "
         f"({set1[worst[1]].label}) x ({set1[worst[2]].label})")
    emit(f"  diagonal range: min {min(M1[i,i] for i in range(len(set1))):.18g}, "
         f"max {max(M1[i,i] for i in range(len(set1))):.18g}")
    emit("  diagonal M_ii by radius (single-window form value):")
    for i, w in enumerate(set1):
        emit(f"    {w.label}: {M1[i,i]:.18g}")

    emit("")
    emit("[restricted radii] lambda_min on radii >= threshold (all diagonals positive there)")
    for lo in (8, 10, 12, 15):
        sub = M1[lo:, lo:]
        emit(f"  radii >= {mp.nstr(radii[lo], 4)}: lambda_min = "
             f"{np.linalg.eigvalsh(sub)[0]:.18g}")
    best_r = None
    for i, j in itertools.combinations(range(8, len(set1)), 2):
        lam = np.linalg.eigvalsh(M1[np.ix_([i, j], [i, j])])[0]
        if best_r is None or lam < best_r[0]:
            best_r = (lam, i, j)
    emit(f"  worst 2x2 among radii >= 0.46: lambda_min = {best_r[0]:.18g} on "
         f"({set1[best_r[1]].label}) x ({set1[best_r[2]].label})")

    emit("")
    emit(f"runtime seconds = {time.time() - start:.2f}")
    emit("Labels: Gram-form positivity numerics on window spans; evidence only.")


if __name__ == "__main__":
    main()
