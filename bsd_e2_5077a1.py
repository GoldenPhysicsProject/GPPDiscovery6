#!/usr/bin/env python3
"""E2 statistic on 5077a1 (rank 3; r_an = 3 known only numerically).

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.
GRH(E)-track experiment reusing bsd_e2_gram_forms.gram: the constrained
minimum min{Q(f) : fhat(0)=1} of the weight-2 Weil form. Under GRH(E)
it is >= r_an. For 5077a1 no theorem certifies r_an = 3 (analytic rank
>= 4 is not excluded by proof; r_an = 3 rests on numerical L-value
computations), so: statistic landing at 3 = the conditional machinery
agreeing with the numerical r_an; landing elsewhere = implementation
error or a surprise. Either way NUMERICAL, and it says nothing about
rank E(Q) without the BSD identity track.
"""
import numpy as np

from bsd_e2_gram_forms import W, gram

CURVE_5077 = {"a": (0, 0, 1, -7, 6), "N": 5077, "w": -1, "rank": 3}


def main():
    print("E2 constrained-minimum statistic on 5077a1 -- NUMERICAL only")
    print("GRH(E) track: constrained min >= r_an conditionally; not BSD.\n")
    print(f"== 5077a1  a={CURVE_5077['a']} N=5077 algebraic rank 3 (known),")
    print("   r_an = 3 numerically (no theorem certifies analytic rank 3)")
    for L in (1.5, 2.5, 3.5, 4.5):
        m = int(L / W)
        centres = [i * W for i in range(m)]
        G = gram(CURVE_5077, centres)
        ev = np.linalg.eigvalsh(G)
        v = np.array([W if x == 0 else 2 * W for x in centres])
        try:
            cmin = 1.0 / (v @ np.linalg.solve(G, v))
        except np.linalg.LinAlgError:
            cmin = float("nan")
        print(f"  L={L:.1f} dim={m} lambda_min={ev[0]:+.6f} lambda_max={ev[-1]:.3f} "
              f"constrained_min={cmin:.4f} (numerical r_an=3)")


if __name__ == "__main__":
    main()
