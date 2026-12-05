#!/usr/bin/env python3
"""Window-class crossing refinement (Turbo routing, bridge 07861b2e).

EVIDENCE ONLY: numeric values, not proof.  Refines the family scan
between a = 0.60 and a = 0.65 in steps of 0.01 at the N=600/T=1200
standard, reusing gaussian_window_family_scan.py machinery, then
bisects the sign change of pole + arch_neg to a bracket of width
<= 0.002.  Full decomposition (zero_sum, pole, arch_neg, arch_far,
residual) is printed at every radius evaluated.
"""

import importlib.util
import time
from pathlib import Path

import mpmath as mp

mp.mp.dps = 30

HERE = Path(__file__).parent
LOG_PATH = HERE / "gaussian_window_crossing_refine.log"

spec = importlib.util.spec_from_file_location(
    "scan", HERE / "gaussian_window_family_scan.py")
scan = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scan)

fmt = scan.fmt
_lines = []


def emit(s=""):
    _lines.append(s)
    print(s, flush=True)
    LOG_PATH.write_text("\n".join(_lines) + "\n")


def main():
    start = time.time()
    emit("Gaussian/window crossing refinement — a in [0.60, 0.65], N=600, T=1200")
    emit("EVIDENCE ONLY: numeric values, not proof.")
    emit(f"mpmath version: {mp.__version__}; dps = {mp.mp.dps}")
    emit(f"zeros source: mpmath.zetazero(n), n = 1..{scan.N_POS} (positive ordinates; both signs summed)")
    emit(f"Gauss-Legendre nodes per radius: {scan.GL_N}; archimedean truncation T = {scan.T_ARCH}")
    emit("machinery imported from gaussian_window_family_scan.py (identical BumpTransform/analyse)")

    t0 = mp.findroot(scan.rho_bar, mp.mpf("6.29"))
    emit(f"rho_bar(0) = {fmt(scan.rho_bar(0))}")
    emit(f"t0 (rho_bar root) = {fmt(t0)}")

    zeros = [mp.im(mp.zetazero(n)) for n in range(1, scan.N_POS + 1)]
    emit(f"gamma_1 = {fmt(zeros[0])}; gamma_{scan.N_POS} = {fmt(zeros[-1])}")

    rows = {}

    def evaluate(a):
        key = mp.nstr(a, 8)
        if key not in rows:
            bt = scan.BumpTransform(a)
            r = scan.analyse(bt, zeros, t0)
            rows[key] = (a, r)
            emit("")
            emit(f"[a = {fmt(a)}] raw bump")
            emit(f"  zero_sum (both signs) = {fmt(r['zero_sum'])}")
            emit(f"  pole pair             = {fmt(r['pole'])}")
            emit(f"  arch_neg |t|<t0       = {fmt(r['arch_neg'])}")
            emit(f"  arch_far |t|>t0       = {fmt(r['arch_far'])}")
            emit(f"  residual zero-rhs     = {fmt(r['residual'])}")
            emit(f"  pole + arch_neg       = {fmt(r['pole_plus_arch_neg'])}")
            emit(f"  elapsed seconds       = {time.time() - start:.2f}")
        return rows[key][1]

    grid = [mp.mpf(s) for s in ("0.60", "0.61", "0.62", "0.63", "0.64", "0.65")]
    for a in grid:
        evaluate(a)

    # locate sign change on the grid, then bisect
    lo = hi = None
    for a0, a1 in zip(grid, grid[1:]):
        if evaluate(a0)["pole_plus_arch_neg"] < 0 <= evaluate(a1)["pole_plus_arch_neg"]:
            lo, hi = a0, a1
            break
    assert lo is not None, "no sign change on grid"

    emit("")
    emit(f"grid sign change bracket: [{fmt(lo)}, {fmt(hi)}]")
    while hi - lo > mp.mpf("0.002"):
        mid = (lo + hi) / 2
        if evaluate(mid)["pole_plus_arch_neg"] < 0:
            lo = mid
        else:
            hi = mid
        emit(f"bisection bracket: [{fmt(lo)}, {fmt(hi)}] width {fmt(hi - lo)}")

    emit("")
    emit("TABLE: pole + arch_neg vs radius (raw bump), crossing refinement")
    emit("a | pole | arch_neg | pole+arch_neg | arch_far | residual")
    for key in sorted(rows, key=lambda k: rows[k][0]):
        a, r = rows[key]
        emit(" | ".join([fmt(a), fmt(r["pole"]), fmt(r["arch_neg"]),
                         fmt(r["pole_plus_arch_neg"]), fmt(r["arch_far"]),
                         fmt(r["residual"])]))

    emit("")
    emit(f"crossing bracket: a* in [{fmt(lo)}, {fmt(hi)}], "
         f"pole+arch_neg(lo) = {fmt(evaluate(lo)['pole_plus_arch_neg'])}, "
         f"pole+arch_neg(hi) = {fmt(evaluate(hi)['pole_plus_arch_neg'])}")
    emit(f"runtime seconds = {time.time() - start:.2f}")
    emit("Labels: window-class crossing refinement; evidence only, not proof.")
    print(f"log written: {LOG_PATH}")


if __name__ == "__main__":
    main()
