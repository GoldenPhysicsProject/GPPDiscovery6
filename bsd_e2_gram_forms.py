#!/usr/bin/env python3
"""E2: finite explicit-formula Gram forms for 11a1, 37a1, 389a1.

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.
This is a GRH(E)-track experiment: the Weil explicit-formula quadratic form
for L(E,s), NOT a BSD test.

Gram form: basis of even triangular bumps phi_i(u) (centres x_i, half-width w)
in the log-window variable u. With fhat_i(t) = int phi_i(u) cos(tu) du and
R_ij(u) = (1/2pi) int fhat_i(t) fhat_j(t) e^{itu} dt (autocorrelation),

  G_ij = (1/2pi) int fhat_i fhat_j [log N - 2 log(2pi) + 2 Re psi(1+it)] dt
         - sum_n Lambda_E(n)/n * R_ij(log n)

(Prime weight is Lambda_E(n)/n because the centre is s=1, not s=1/2.)

Under GRH(E) this equals sum_rho fhat_i(gamma_rho) fhat_j(gamma_rho) >= 0,
so G is PSD and the constrained minimum  min{ Q(f) : fhat(0)=1 }
= 1/(v^T G^{-1} v), v_i = fhat_i(0), is >= r_an (central zeros contribute
r_an * 1). We record lambda_min(G) and the constrained minimum vs window.
If the archimedean constants were wrong, the constrained minimum would not
sit at/above 0, 1, 2 for ranks 0, 1, 2 -- that is the implementation falsifier.
"""
import math
import numpy as np
from scipy.special import digamma

from bsd_e1_special_values import CURVES, a_p, disc_c4, primes_upto

W = 0.5  # bump half-width


def lambda_E(a, nmax):
    """Lambda_E(n): (alpha^k+beta^k) log p at prime powers, else 0."""
    disc, _ = disc_c4(a)
    lam = {}
    for p in primes_upto(nmax):
        ap = a_p(a, p)
        pk, k = p, 1
        # alpha^k+beta^k via recurrence s_k = ap s_{k-1} - p s_{k-2}
        s_prev2, s_prev1 = 2, ap
        while pk <= nmax:
            if disc % p == 0:
                sk = ap ** k
            else:
                sk = s_prev1
            lam[pk] = sk * math.log(p)
            s_prev2, s_prev1 = s_prev1, ap * s_prev1 - p * s_prev2
            pk *= p
            k += 1
    return lam


def fhat(t, x):
    """FT of even triangular bump(s): pair at +-x (single bump if x=0)."""
    out = np.empty_like(t)
    nz = t != 0
    base = 4 * np.sin(t[nz] * W / 2) ** 2 / (W * t[nz] ** 2)
    out[nz] = (1 if x == 0 else 2 * np.cos(t[nz] * x)) * base
    out[~nz] = W if x == 0 else 2 * W
    return out


def gram(curve, centres):
    a, N = curve["a"], curve["N"]
    m = len(centres)
    # archimedean part: t-grid integral
    t = np.arange(0.0, 400.0, 0.02)
    dens = (math.log(N) - 2 * math.log(2 * math.pi) + 2 * np.real(digamma(1 + 1j * t))) / (2 * math.pi)
    F = np.array([fhat(t, x) for x in centres])  # m x T
    arch = (F * dens) @ F.T * 0.02 * 2  # even integrand: double half-line
    # prime part: R_ij(u) by numeric autocorrelation on u-grid
    Lmax = centres[-1] + W
    u = np.arange(-2 * Lmax, 2 * Lmax + 1e-9, 0.01)
    phi = np.array([
        np.maximum(0.0, 1 - np.abs(np.abs(u) - x) / W) for x in centres
    ])
    # R_ij(u) = int phi_i(v) phi_j(v-u) dv via correlation
    lam = lambda_E(a, int(math.exp(2 * Lmax)) + 2)
    prime = np.zeros((m, m))
    for n, ln in lam.items():
        un = math.log(n)
        shift = int(round(un / 0.01))
        if shift >= len(u):
            continue
        # R_ij(un) = sum_v phi_i(v) phi_j(v-un) * du
        if shift == 0:
            R = phi @ phi.T * 0.01
        else:
            R = phi[:, shift:] @ phi[:, :-shift].T * 0.01
        prime += 2 * ln / n * R  # factor 2: both contour edges (s=1+-it)
    # No pole term: L(E,s) is entire; the Gamma pole at s=0 is cancelled
    # by the trivial zero of L(E,s), so Lambda'/Lambda has no pole there.
    return arch - prime


def main():
    print("E2 explicit-formula Gram forms -- NUMERICAL evidence only (GRH(E) track)")
    print("BSD is OPEN; constrained min >= r_an is a GRH(E) statement, not BSD.\n")
    for name, cur in CURVES.items():
        print(f"== {name}  N={cur['N']} known rank {cur['rank']}")
        for L in (1.5, 2.5, 3.5, 4.5):
            m = int(L / W)
            centres = [i * W for i in range(m)]
            G = gram(cur, centres)
            ev = np.linalg.eigvalsh(G)
            v = np.array([W if x == 0 else 2 * W for x in centres])
            try:
                cmin = 1.0 / (v @ np.linalg.solve(G, v))
            except np.linalg.LinAlgError:
                cmin = float("nan")
            print(f"  L={L:.1f} dim={m} lambda_min={ev[0]:+.6f} lambda_max={ev[-1]:.3f} "
                  f"constrained_min={cmin:.4f} (r_an={cur['rank']})")
        print()


if __name__ == "__main__":
    main()
