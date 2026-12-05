#!/usr/bin/env python3
"""Resume crossing refinement after SIGTERM killed the first run at a=0.62.

Parses completed radii (0.60, 0.61, 0.62) from the existing log,
computes the remaining grid radii 0.63, 0.64, 0.65 and bisection
midpoints with identical machinery, appends to the same log, and
emits the full table and crossing bracket.
"""

import importlib.util
import re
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


def parse_completed(text):
    rows = {}
    pat = re.compile(
        r"\[a = ([\d.]+)\] raw bump\n"
        r"  zero_sum \(both signs\) = (\S+)\n"
        r"  pole pair\s+= (\S+)\n"
        r"  arch_neg \|t\|<t0\s+= (\S+)\n"
        r"  arch_far \|t\|>t0\s+= (\S+)\n"
        r"  residual zero-rhs\s+= (\S+)\n"
        r"  pole \+ arch_neg\s+= (\S+)")
    for m in pat.finditer(text):
        rows[m.group(1)] = {
            "a": mp.mpf(m.group(1)), "pole": m.group(3),
            "arch_neg": m.group(4), "arch_far": m.group(5),
            "residual": m.group(6), "pole_plus_arch_neg": m.group(7)}
    return rows


def main():
    start = time.time()
    text = LOG_PATH.read_text()
    done = parse_completed(text)
    assert set(done) == {"0.6", "0.61", "0.62"}, done.keys()

    def emit(s=""):
        print(s, flush=True)
        with LOG_PATH.open("a") as f:
            f.write(s + "\n")

    emit("")
    emit("[resume] first run terminated (SIGTERM) after a = 0.62; "
         "remaining grid and bisection recomputed here with identical machinery")

    t0 = mp.findroot(scan.rho_bar, mp.mpf("6.29"))
    zeros = [mp.im(mp.zetazero(n)) for n in range(1, scan.N_POS + 1)]
    emit(f"[resume] gamma_1 = {fmt(zeros[0])}; gamma_{scan.N_POS} = {fmt(zeros[-1])}")

    rows = dict(done)

    def evaluate(a):
        key = fmt(a)
        if key not in rows:
            bt = scan.BumpTransform(a)
            r = scan.analyse(bt, zeros, t0)
            emit("")
            emit(f"[a = {fmt(a)}] raw bump")
            emit(f"  zero_sum (both signs) = {fmt(r['zero_sum'])}")
            emit(f"  pole pair             = {fmt(r['pole'])}")
            emit(f"  arch_neg |t|<t0       = {fmt(r['arch_neg'])}")
            emit(f"  arch_far |t|>t0       = {fmt(r['arch_far'])}")
            emit(f"  residual zero-rhs     = {fmt(r['residual'])}")
            emit(f"  pole + arch_neg       = {fmt(r['pole_plus_arch_neg'])}")
            emit(f"  elapsed seconds (resume) = {time.time() - start:.2f}")
            rows[key] = {"a": a, "pole": fmt(r["pole"]),
                         "arch_neg": fmt(r["arch_neg"]),
                         "arch_far": fmt(r["arch_far"]),
                         "residual": fmt(r["residual"]),
                         "pole_plus_arch_neg": fmt(r["pole_plus_arch_neg"])}
        return mp.mpf(rows[key]["pole_plus_arch_neg"])

    for s in ("0.63", "0.64", "0.65"):
        evaluate(mp.mpf(s))

    lo, hi = mp.mpf("0.61"), mp.mpf("0.62")
    emit("")
    emit(f"grid sign change bracket: [{fmt(lo)}, {fmt(hi)}]")
    while hi - lo > mp.mpf("0.002"):
        mid = (lo + hi) / 2
        if evaluate(mid) < 0:
            lo = mid
        else:
            hi = mid
        emit(f"bisection bracket: [{fmt(lo)}, {fmt(hi)}] width {fmt(hi - lo)}")

    emit("")
    emit("TABLE: pole + arch_neg vs radius (raw bump), crossing refinement")
    emit("a | pole | arch_neg | pole+arch_neg | arch_far | residual")
    for key in sorted(rows, key=lambda k: rows[k]["a"]):
        r = rows[key]
        emit(" | ".join([key, r["pole"], r["arch_neg"],
                         r["pole_plus_arch_neg"], r["arch_far"],
                         r["residual"]]))

    emit("")
    emit(f"crossing bracket: a* in [{fmt(lo)}, {fmt(hi)}], "
         f"pole+arch_neg(lo) = {rows[fmt(lo)]['pole_plus_arch_neg']}, "
         f"pole+arch_neg(hi) = {rows[fmt(hi)]['pole_plus_arch_neg']}")
    emit(f"resume runtime seconds = {time.time() - start:.2f}")
    emit("Labels: window-class crossing refinement; evidence only, not proof.")
    print(f"log updated: {LOG_PATH}")


if __name__ == "__main__":
    main()
