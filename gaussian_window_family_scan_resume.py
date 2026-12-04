#!/usr/bin/env python3
"""Resume the family scan after a runtime restart killed the first run.

The first run of gaussian_window_family_scan.py completed radii
0.30..0.55 (written incrementally to gaussian_window_family_scan.log)
before the runtime restarted.  This resume recomputes the remaining
radii 0.60, 0.65, 0.68 with the identical machinery (imported from
gaussian_window_family_scan.py), appends their sections to the same
log, and emits the full table, parsing the completed rows from the
existing log text so every printed digit is preserved.
"""

import importlib.util
import re
import time
from pathlib import Path

import mpmath as mp

mp.mp.dps = 30

HERE = Path(__file__).parent
LOG_PATH = HERE / "gaussian_window_family_scan.log"

spec = importlib.util.spec_from_file_location(
    "scan", HERE / "gaussian_window_family_scan.py")
scan = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scan)

fmt = scan.fmt
MISSING = [mp.mpf(s) for s in ("0.60", "0.65", "0.68")]


def parse_completed(text):
    """radius string -> dict of printed component strings."""
    rows = {}
    raw_re = re.compile(
        r"\[a = ([\d.]+)\] raw bump\n"
        r"  zero_sum \(both signs\) = (\S+)\n"
        r"  pole pair\s+= (\S+)\n"
        r"  arch_neg \|t\|<t0\s+= (\S+)\n"
        r"  arch_far \|t\|>t0\s+= (\S+)\n"
        r"  residual zero-rhs\s+= (\S+)\n"
        r"  pole \+ arch_neg\s+= (\S+)")
    pk_re = re.compile(
        r"\[a = ([\d.]+), b = ([\d.]+), c = (\S+)\] pole-killed pair\n"
        r"  zero_sum \(both signs\) = (\S+)\n"
        r"  pole pair\s+= (\S+)\n"
        r"  arch_neg \|t\|<t0\s+= (\S+)\n"
        r"  arch_far \|t\|>t0\s+= (\S+)\n"
        r"  residual zero-rhs\s+= (\S+)\n"
        r"  pole \+ arch_neg\s+= (\S+)")
    for m in raw_re.finditer(text):
        rows[m.group(1)] = {
            "pole": m.group(3), "arch_neg": m.group(4),
            "arch_far": m.group(5), "residual": m.group(6),
            "pole_plus_arch_neg": m.group(7)}
    for m in pk_re.finditer(text):
        r = rows.setdefault(m.group(1), {})
        r.update({"b": m.group(2), "c": m.group(3),
                  "pk_arch_neg": m.group(6), "pk_arch_far": m.group(7),
                  "pk_residual": m.group(8)})
    return rows


def main():
    start = time.time()
    text = LOG_PATH.read_text()
    completed = parse_completed(text)
    assert set(completed) == {"0.3", "0.35", "0.4", "0.45", "0.5", "0.55"}, completed.keys()

    lines = []

    def emit(s=""):
        lines.append(s)
        print(s, flush=True)
        with LOG_PATH.open("a") as f:
            f.write(s + "\n")

    emit("")
    emit("[resume] runtime restart ended the first run after a = 0.55; "
         "radii 0.60, 0.65, 0.68 recomputed here with identical machinery")

    t0 = mp.findroot(scan.rho_bar, mp.mpf("6.29"))
    zeros = [mp.im(mp.zetazero(n)) for n in range(1, scan.N_POS + 1)]
    emit(f"[resume] gamma_1 = {fmt(zeros[0])}; gamma_{scan.N_POS} = {fmt(zeros[-1])}")

    bt_b = scan.BumpTransform(mp.mpf("0.45"))
    rb = scan.analyse(bt_b, zeros, t0)

    new_rows = {}
    for a in MISSING:
        bt = scan.BumpTransform(a)
        ra = scan.analyse(bt, zeros, t0)
        c = bt.pole_moment() / bt_b.pole_moment()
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
        emit(f"[a = {fmt(a)}, b = {fmt(mp.mpf('0.45'))}, c = {fmt(c)}] pole-killed pair")
        emit(f"  zero_sum (both signs) = {fmt(pk['zero_sum'])}")
        emit(f"  pole pair             = {fmt(pk['pole'])}")
        emit(f"  arch_neg |t|<t0       = {fmt(pk['arch_neg'])}")
        emit(f"  arch_far |t|>t0       = {fmt(pk['arch_far'])}")
        emit(f"  residual zero-rhs     = {fmt(pk['residual'])}")
        emit(f"  pole + arch_neg       = {fmt(pk['pole_plus_arch_neg'])}")
        emit(f"  elapsed seconds (resume) = {time.time() - start:.2f}")
        new_rows[fmt(a)] = {
            "b": fmt(mp.mpf("0.45")), "c": fmt(c),
            "pole": fmt(ra["pole"]), "arch_neg": fmt(ra["arch_neg"]),
            "pole_plus_arch_neg": fmt(ra["pole_plus_arch_neg"]),
            "arch_far": fmt(ra["arch_far"]), "residual": fmt(ra["residual"]),
            "pk_arch_neg": fmt(pk["arch_neg"]),
            "pk_arch_far": fmt(pk["arch_far"]),
            "pk_residual": fmt(pk["residual"])}

    emit("")
    emit("TABLE: pole + arch_neg vs radius (raw bump), with pole-killed comparison")
    emit("a | b | c | raw pole | raw arch_neg | raw pole+arch_neg | raw arch_far | raw residual | pk arch_neg | pk arch_far | pk residual")
    order = ["0.3", "0.35", "0.4", "0.45", "0.5", "0.55", "0.6", "0.65", "0.68"]
    all_rows = {**completed, **new_rows}
    for a in order:
        r = all_rows[a]
        emit(" | ".join([
            a, r["b"], r["c"], r["pole"], r["arch_neg"],
            r["pole_plus_arch_neg"], r["arch_far"], r["residual"],
            r["pk_arch_neg"], r["pk_arch_far"], r["pk_residual"]]))

    emit("")
    emit(f"resume runtime seconds = {time.time() - start:.2f}")
    emit("Labels: window-family pole/negative-rho_bar cancellation scan; evidence only, not proof.")
    print(f"log updated: {LOG_PATH}")


if __name__ == "__main__":
    main()
