#!/usr/bin/env python3
"""Connected-transport pole-correction test (Theorem 8 shape probe).

NUMERICAL EVIDENCE ONLY: not a proof; no banked claims.

Background (bench record, 2026-12-06): Heart's lattice prime delay at
Delta = 1 + i*tau pairs with a window F as Q(F) = sum_n -2*Lambda(n)/n *
g(log n), while the e_corr prime term is Prime(F) = sum_n 2*Lambda(n)/sqrt(n)
* g(log n), g the autocorrelation of F.  Per-seam transport by sqrt(n) is
unbounded as an operator, so the transport must be one connected map
(Theorem 8 form); the Codex no-go bites at alpha = -1/2.

Candidate connected shape tested here: the half-density gauge pair
F+ = e^{u/2} F, F- = e^{-u/2} F.  Their cross-correlation
b(v) = int F+(u) F-(u-v) du equals e^{v/2} g(v) identically, so the gauge
pair transports every seam at once (algebra, checked at grid level only).

Open shape questions measured here, on pole-killed windows
F_a = bump(u,a) - c*bump(u,0.45) with int F cosh(u/2) du = 0:
  1. Does the one-sided gauge exit the pole-killed class?
     (pole functional L(H) = int H(u) cosh(u/2) du for H = F+, F-)
  2. How does the gauge norm ratio ||F+-||/||F|| grow with window radius a?
     (finite-window shadow of the unboundedness at the alpha = -1/2 pole
     character)
  3. If the transported windows are re-pole-killed by a rank-one correction
     (subtract c+- * G0, G0 = bump(u,w0), c chosen so L = 0), how much does
     the correction spoil the seam matching?  Residual
     R = Prime(F) + Q_cross(corrected F+, corrected F-),
     Q_cross = sum_n -2*Lambda(n)/n * b(log n).
     R = 0 would mean gauge + rank-one pole correction is an exact connected
     transport on these windows; R != 0 measures the spoilage.  Two corrector
     widths w0 = 0.45 and 0.30 test whether R is corrector-dependent.

Claimed numbers: every value printed below.  Parameters: u grid
[-2.4, 2.4] with 9601 points (du = 0.0005); seams are prime powers n with
log n < 2a; radii a in {0.68, 1.12, 1.6, 2.2}; corrector widths
w0 in {0.45, 0.30}.  No randomness.  Reproduce with:
  python3 connected_transport_pole_correction_test.py
"""
import time
from pathlib import Path
import numpy as np

LOG_PATH = Path(__file__).with_name("connected_transport_pole_correction_test.log")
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


def von_mangoldt(n):
    # Lambda(n) = log p if n = p^k, else 0
    m = n
    p = 2
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            return np.log(p) if m == 1 else 0.0
        p += 1 if p == 2 else 2
    return np.log(n) if n > 1 else 0.0


def main():
    start = time.time()
    emit("Connected-transport pole-correction test (Theorem 8 shape probe)")
    emit("NUMERICAL EVIDENCE ONLY: not a proof; no banked claims.")
    emit(f"numpy {np.__version__}")
    u = np.linspace(-2.4, 2.4, 9601)
    du = u[1] - u[0]
    emit(f"grid: u in [-2.4, 2.4], {len(u)} points, du = {du:.6g}")

    def L(H):
        return np.trapz(H * np.cosh(u / 2), u)

    def corr(A, B, v):
        return np.trapz(A * np.interp(u - v, u, B, left=0, right=0), u)

    def pole_killed(a, w0=0.45):
        F = bump(u, a)
        G = bump(u, w0)
        c = L(F) / L(G)
        return F - c * G

    seams_all = [n for n in range(2, 200) if von_mangoldt(n) > 0]
    lam = {n: von_mangoldt(n) for n in seams_all}

    for a in [0.68, 1.12, 1.6, 2.2]:
        F = pole_killed(a)
        active = [n for n in seams_all if np.log(n) < 2 * a]
        g = {n: corr(F, F, np.log(n)) for n in active}
        prime = sum(2 * lam[n] / np.sqrt(n) * g[n] for n in active)
        Fp = np.exp(u / 2) * F
        Fm = np.exp(-u / 2) * F
        # gauge-pair algebra sanity at grid level (definitional)
        gauge_err = max(abs(corr(Fp, Fm, np.log(n)) - np.sqrt(n) * g[n]) for n in active)
        q_cross = sum(-2 * lam[n] / n * corr(Fp, Fm, np.log(n)) for n in active)
        normF = np.sqrt(np.trapz(F * F, u))
        ratio_p = np.sqrt(np.trapz(Fp * Fp, u)) / normF
        ratio_m = np.sqrt(np.trapz(Fm * Fm, u)) / normF
        emit(f"a={a} seams={active}")
        emit(f"  L(F)={L(F):.6e}  Prime(F)={prime:.18g}")
        emit(f"  gauge sanity max|b(log n)-sqrt(n)g(log n)|={gauge_err:.6e}")
        emit(f"  Prime(F)+Q_cross(gauge pair)={prime + q_cross:.6e}")
        emit(f"  pole exit: L(F+)={L(Fp):.18g}  L(F-)={L(Fm):.18g}")
        emit(f"  norm ratios: ||F+||/||F||={ratio_p:.18g}  ||F-||/||F||={ratio_m:.18g}")
        for w0 in [0.45, 0.30]:
            G0 = bump(u, w0)
            cp = L(Fp) / L(G0)
            cm = L(Fm) / L(G0)
            Fpc = Fp - cp * G0
            Fmc = Fm - cm * G0
            q_corr = sum(-2 * lam[n] / n * corr(Fpc, Fmc, np.log(n)) for n in active)
            R = prime + q_corr
            emit(f"  corrector w0={w0}: c+={cp:.18g} c-={cm:.18g} "
                 f"L(F+c)={L(Fpc):.3e} L(F-c)={L(Fmc):.3e}")
            emit(f"    residual R=Prime+Q_cross(corrected)={R:.18g}  "
                 f"R/|Prime|={R / abs(prime):.18g}")
    emit(f"runtime seconds = {time.time() - start:.2f}")
    emit("Reading guide: gauge pair is exact algebra; the measured content is "
         "the pole exit, the norm-ratio growth in a, and whether the rank-one "
         "pole correction leaves R at grid level or spoils seam matching.")


if __name__ == "__main__":
    main()
