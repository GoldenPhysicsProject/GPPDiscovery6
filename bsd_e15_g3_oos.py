#!/usr/bin/env python3
"""E15: G3 out-of-sample envelope test.

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.
GRH(E)-track experiment: the constrained minimum min{Q_E(f) :
fhat(0)=1} is >= r_an only under GRH(E). Phase 14 fitted the loose
heuristic envelope epsilon_heur(L,N) = 6*(log N)*exp(-2.5L) to six
curves (11a1, 37a1, 389a1, 571a1, 5077a1, 245310bs8). This phase
tests that pre-registered envelope on six curves outside the fit.
Any err = constrained_min - r_an above epsilon_heur kills the
envelope; all-pass leaves it a heuristic sample envelope, not a
theorem. It bounds no rank either way.

Curves (analytic rank and minimal model pinned firsthand from the
LMFDB curve pages, read 2026-12-05):
  14.a1 (Cremona 14a5)  N=14  r_an=0  [1,0,1,-2731,-55146]
  26.a1 (Cremona 26a2)  N=26  r_an=0  [1,0,1,-460,-3830]
  43a1                  N=43  r_an=1  [0,1,1,0,0]
  53a1                  N=53  r_an=1  [1,-1,1,0,0]
  61a1                  N=61  r_an=1  [1,0,0,-2,1]
  433a1                 N=433 r_an=2  [1,0,0,0,1]
Small conductors make epsilon_heur tightest (small log N), the
571a1 failure mode of Phase 14. Machinery imported unchanged from
bsd_e14_g3_uniformity (exact triangular autocorrelation,
Gauss-Legendre archimedean quadrature with refined check, corrected
a_p with brute-force cross-checks).
"""
import math

import numpy as np

from bsd_e14_g3_uniformity import (NMAX, WINDOWS, W, arch_part,
                                   arch_setup, constrained_min, fhat,
                                   lambda_E, prime_part, prime_sums)
from bsd_e1_special_values import primes_upto

CURVES = {
    "14a5": {"a": (1, 0, 1, -2731, -55146), "N": 14, "r_an": 0,
             "lmfdb": "14.a1"},
    "26a2": {"a": (1, 0, 1, -460, -3830), "N": 26, "r_an": 0,
             "lmfdb": "26.a1"},
    "43a1": {"a": (0, 1, 1, 0, 0), "N": 43, "r_an": 1,
             "lmfdb": "43.a1"},
    "53a1": {"a": (1, -1, 1, 0, 0), "N": 53, "r_an": 1,
             "lmfdb": "53.a1"},
    "61a1": {"a": (1, 0, 0, -2, 1), "N": 61, "r_an": 1,
             "lmfdb": "61.a1"},
    "433a1": {"a": (1, 0, 0, 0, 1), "N": 433, "r_an": 2,
              "lmfdb": "433.a1"},
}


def epsilon_heur(L, N):
    return 6.0 * math.log(N) * math.exp(-2.5 * L)


def main():
    print("E15 G3 out-of-sample envelope test -- NUMERICAL only "
          "(GRH(E) track)")
    print("BSD is OPEN; constrained min >= r_an is GRH(E)-conditional.")
    print("Pre-registered envelope: epsilon_heur(L,N) = "
          "6*(log N)*exp(-2.5L) (Phase 14 fit).")
    print("Verdict rule: any err > epsilon_heur kills the envelope.\n")

    max_centres = [i * W for i in range(int(WINDOWS[-1] / W))]
    t_b, wt_b = arch_setup(600.0, 0.25, 16)
    t_r, wt_r = arch_setup(1200.0, 0.125, 20)
    F_b = np.array([fhat(t_b, x) for x in max_centres])
    F_r = np.array([fhat(t_r, x) for x in max_centres])

    worst_ratio = 0.0
    worst_where = None
    failures = []
    for name, cur in CURVES.items():
        lam, ap, check = lambda_E(cur["a"], NMAX)
        dgrid, ns, _, Kmat, wts = prime_sums(lam)
        print(f"== {name} (LMFDB {cur['lmfdb']})  N={cur['N']} "
              f"logN={math.log(cur['N']):.4f} r_an={cur['r_an']} "
              f"(LMFDB page, read 2026-12-05)")
        print(f"   a_p brute-force cross-check (p<=100, bad p<=1000): "
              f"{check}")
        print("   a_p (p<=23):", {p: ap[p] for p in primes_upto(23)})
        errs = []
        for L in WINDOWS:
            m = int(L / W)
            centres = max_centres[:m]
            P = prime_part(centres, dgrid, ns, Kmat, wts)
            G = arch_part(cur["N"], F_b[:m], t_b, wt_b) - P
            G = (G + G.T) / 2
            ev = np.linalg.eigvalsh(G)
            cmin = constrained_min(G, centres)
            G_r = arch_part(cur["N"], F_r[:m], t_r, wt_r) - P
            cmin_r = constrained_min((G_r + G_r.T) / 2, centres)
            err = cmin - cur["r_an"]
            eps = epsilon_heur(L, cur["N"])
            ratio = err / eps
            errs.append(err)
            if ratio > worst_ratio:
                worst_ratio, worst_where = ratio, (name, L)
            if err > eps:
                failures.append((name, L, err, eps))
            print(f"   L={L:.1f} dim={m} lambda_min={ev[0]:+.6e} "
                  f"constrained_min={cmin:.10f} err={err:+.6e} "
                  f"epsilon_heur={eps:.6e} err/eps={ratio:.4f} "
                  f"refined_delta={abs(cmin_r - cmin):.2e}")
        mono = all(errs[i] > errs[i + 1] for i in range(len(errs) - 1))
        print(f"   strictly decreasing err: {mono}\n")

    print("== Verdict")
    print(f"   worst err/epsilon_heur = {worst_ratio:.4f} at "
          f"{worst_where[0]}, L={worst_where[1]}")
    if failures:
        print("   ENVELOPE KILLED: err exceeds epsilon_heur at:")
        for name, L, err, eps in failures:
            print(f"     {name} L={L}: err={err:.6e} > eps={eps:.6e}")
    else:
        print("   No err exceeds epsilon_heur on these six "
              "out-of-sample curves.")
        print("   The envelope survives this test as a HEURISTIC "
              "sample envelope only;")
        print("   it is not a theorem, and an untested curve could "
              "still violate it.")
    print("   NUMERICAL either way; nothing here bounds rank.")


if __name__ == "__main__":
    main()
