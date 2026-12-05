#!/usr/bin/env python3
"""E20: unconditional section-2(a) attempt via zero-density control.

NUMERICAL/HEURISTIC only. BSD is OPEN; nothing here is progress on BSD.

Question (identity track section 2(a)): can the GRH(E) dependence of
the E2 constrained-minimum statistic be removed for the lower bound
min >= r_an - error, using the explicit formula plus zero-density
estimates for L(E,s)?

Decomposition (unconditional, explicit formula): for even f with
fhat(0)=1, in the normalization where the central point is s=1 and
zeros are rho = 1 + delta + i*gamma (delta in (-1/2, 1/2)),

  Q_E(f) = r_an * fhat(0)^2
           + sum_{on-line rho} fhat(gamma)^2          (>= 0)
           + sum_{off-line pairs} 2 Re fhat(gamma - i delta)^2.

The off-line pair term is indefinite, but
  2 Re g(gamma - i delta)^2 >= -2 |g(gamma - i delta)^2 - g(gamma)^2|
since 2 g(gamma)^2 >= 0 is dropped. Hence, with g = fhat,

  Q_E(f) >= r_an - B(f),   B(f) = 2 * sum_{off-line rho} H(gamma,delta),
  H(gamma,delta) = |g(gamma-i delta)^2 - g(gamma)^2|
                 <= D(gamma,delta) * (G(gamma,delta) + G(gamma,0)),

where G, D are triangle-inequality bounds from the bump basis:
G = sum_i |c_i| |phihat_i(gamma - i delta)|,
D = sum_i |c_i| |phihat_i(gamma - i delta) - phihat_i(gamma)|.
H(gamma, 0) = 0, so zeros just off the line are not overcharged.

B(f) is bounded by dyadic boxes in (gamma, delta): the count of
zeros with |gamma| <= T_hi and delta >= delta_j is bounded by a
zero-density model Nbound(sigma_j, T_hi), sigma_j = 1/2 + delta_j
(normalized). Two exponent shapes, both with constant C=1 (HEURISTIC:
the literature bounds have non-explicit constants and o(1) terms):

  model A: exponent (5/2)(1-sigma)  [Cossaboom, GL2, T-aspect]
  model B: exponent 2(1-sigma)      [density hypothesis]

Nbound(sigma,T) = C * max(T,1)^exponent, also capped by a total
zero-count model (T/pi)*log(N_E*(T+3)^2/(2pi)^2 + 3) * 2 (both
signs of gamma), itself HEURISTIC with C=1. Sensitivity to the
unknown constant is reported for C = 1, 10, 100.

f is the E2/E14 constrained minimizer f* for each curve and window
(computed from the prime side, exactly as in E14; coefficients
c* = G^{-1} v / (v^T G^{-1} v)). Rank separation needs B(f*) < 1/2.
"""
import math

import numpy as np

from bsd_e14_g3_uniformity import (CURVES, WINDOWS, W, arch_part,
                                   arch_setup, fhat, lambda_E,
                                   prime_part, prime_sums)

SAMPLE = ("11a1", "389a1", "571a1", "245310bs8")
C_MULTS = (1.0, 10.0, 100.0)
E20_WINDOWS = (0.5, 1.0, 1.5, 2.5, 3.5, 4.5, 5.5)


def phihat_complex(z, x):
    """Bump transform at complex z (array), centre x."""
    z = np.asarray(z, dtype=complex)
    base = np.empty_like(z)
    small = np.abs(z) < 1e-6
    base[small] = W * (1 - (z[small] * W) ** 2 / 12)
    zs = z[~small]
    base[~small] = 4 * np.sin(zs * W / 2) ** 2 / (W * zs ** 2)
    return base if x == 0 else 2 * np.cos(z * x) * base


def GD(gamma, delta, centres, c):
    """Triangle bounds G(gamma,delta), D(gamma,delta) for f*."""
    z = gamma - 1j * delta
    G = 0.0
    D = 0.0
    for ci, x in zip(c, centres):
        pc = phihat_complex(np.array([z]), x)[0]
        pr = phihat_complex(np.array([gamma + 0j]), x)[0]
        G += abs(ci) * abs(pc)
        D += abs(ci) * abs(pc - pr)
    return G, D


def H_bound(gamma, delta, centres, c):
    G, D = GD(gamma, delta, centres, c)
    G0, _ = GD(gamma, 0.0, centres, c)
    return D * (G + G0)


def nbound(sigma, T, N_E, model, C):
    """HEURISTIC zero-density count model, constant C (non-explicit
    in the literature; C=1 here is a placeholder, not a theorem)."""
    if T < 1:
        T = 1.0
    expo = (2.5 if model == "A" else 2.0) * (1.0 - sigma)
    dens = C * T ** expo
    total = 2.0 * (T / math.pi) * math.log(N_E * (T + 3) ** 2
                                           / (2 * math.pi) ** 2 + 3)
    return min(dens, C * max(total, 1.0))


def B_bound(centres, c, N_E, model, C):
    """Dyadic-box bound on B(f*) = 2 * sum_offline H(gamma,delta)."""
    total = 0.0
    # gamma boxes: [0,1], [1,2], [2,4], ..., [512,1024]
    edges = [0.0, 1.0] + [2.0 ** k for k in range(1, 11)]
    # delta boxes: fine near 0
    dedges = [0.0, 0.01, 0.02, 0.05, 0.1, 0.15, 0.2, 0.25, 0.3,
              0.35, 0.4, 0.45, 0.5]
    for gi in range(len(edges) - 1):
        t_hi = edges[gi + 1]
        # H decays in gamma; evaluate at box midpoint-ish points and
        # take the max over a small grid inside the box.
        gammas = np.linspace(edges[gi], t_hi, 5)
        for dj in range(len(dedges) - 1):
            d_lo, d_hi = dedges[dj], dedges[dj + 1]
            cnt = nbound(0.5 + d_lo, t_hi, N_E, model, C)
            hmax = max(H_bound(g, d_hi, centres, c) for g in gammas)
            total += cnt * hmax
    return 2.0 * total


def B_bound_sharp(centres, c, N_E, model, C):
    """Sharper variant: summation by parts in delta. Per gamma box,
    sum_i H(gamma_i,delta_i) <= sum_i Hstar(delta_i)
    = int N_box(t) dHstar(t) <= sum_j Nbound(sigma_j,T_hi) * dHstar_j,
    Hstar the cumulative-max envelope of H over the box. Still lossy
    in gamma (cumulative count), but removes the delta overcount."""
    total = 0.0
    edges = [0.0, 1.0] + [2.0 ** k for k in range(1, 11)]
    dedges = [0.0, 0.01, 0.02, 0.05, 0.1, 0.15, 0.2, 0.25, 0.3,
              0.35, 0.4, 0.45, 0.5]
    for gi in range(len(edges) - 1):
        t_hi = edges[gi + 1]
        gammas = np.linspace(edges[gi], t_hi, 5)
        hstar = []
        run = 0.0
        for d in dedges:
            run = max(run, max(H_bound(g, d, centres, c)
                               for g in gammas))
            hstar.append(run)
        for dj in range(len(dedges) - 1):
            cnt = nbound(0.5 + dedges[dj], t_hi, N_E, model, C)
            total += cnt * (hstar[dj + 1] - hstar[dj])
    return 2.0 * total


def main():
    print("E20 zero-density unconditional attempt -- NUMERICAL/HEURISTIC")
    print("BSD is OPEN. Density models use C=1 placeholders; the")
    print("literature constants are non-explicit (see memo).\n")
    max_centres = [i * W for i in range(int(WINDOWS[-1] / W))]
    t_b, wt_b = arch_setup(600.0, 0.25, 16)
    F_b = np.array([fhat(t_b, x) for x in max_centres])

    for name in SAMPLE:
        cur = CURVES[name]
        lam, ap, check = lambda_E(cur["a"], int(math.exp(11)) + 2)
        dgrid, ns, _, Kmat, wts = prime_sums(lam)
        print(f"== {name}  N={cur['N']} r_an={cur['r_an']} "
              f"(a_p check: {check})")
        for L in E20_WINDOWS:
            m = int(L / W)
            centres = max_centres[:m]
            P = prime_part(centres, dgrid, ns, Kmat, wts)
            G = arch_part(cur["N"], F_b[:m], t_b, wt_b) - P
            G = (G + G.T) / 2
            v = np.array([W if x == 0 else 2 * W for x in centres])
            Ginv_v = np.linalg.solve(G, v)
            cmin = 1.0 / (v @ Ginv_v)
            c = Ginv_v / (v @ Ginv_v)
            row = [f"L={L:.1f} cmin={cmin:.6f} "
                   f"err={cmin - cur['r_an']:+.2e} "
                   f"max|c*|={np.max(np.abs(c)):.2e}"]
            for model in ("A", "B"):
                bs = [B_bound(centres, c, cur["N"], model, C)
                      for C in C_MULTS]
                row.append(f"B_{model}(C=1/10/100)="
                           + "/".join(f"{b:.3e}" for b in bs))
            b2 = B_bound_sharp(centres, c, cur["N"], "B", 1.0)
            row.append(f"Bsharp_B(C=1)={b2:.3e}")
            print("   " + "  ".join(row))
        print()

    print("Rank separation needs B(f*) < 0.5. Compare B values above.")
    print("All B values are HEURISTIC (C placeholder); even C=1 is")
    print("not a theorem. NUMERICAL/HEURISTIC only; nothing here")
    print("bounds rank or proves section 2(a).")


if __name__ == "__main__":
    main()
