#!/usr/bin/env python3
"""E14: G3 uniformity scan for the E2 constrained-minimum statistic.

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.
GRH(E)-track experiment: for the weight-2 Weil explicit-formula form
Q_E, the constrained minimum min{Q_E(f) : fhat(0)=1} is >= r_an only
under GRH(E) (zeros on Re(s)=1). This scan measures how the finite-
basis error min - r_an decays with window L across conductors. It
tests the shape of G3 (bsd_identity_track_memo.md section 3): an
error bound epsilon(L, N_E) computable from conductor data alone.
It does not connect r_an to rank E(Q), and no epsilon fitted here
is a theorem.

Machinery: E2 basis (even triangular bumps, half-width W=0.5,
centres 0, W, 2W, ...; windows L = 1.5..5.5, nested subspaces) and
E2 Gram formula

  G_ij = (1/2pi) int fhat_i fhat_j [log N - 2log(2pi)
         + 2 Re psi(1+it)] dt - sum_n Lambda_E(n)/n R_ij(log n),

with two accuracy upgrades over E2's discretization, recorded here:
(1) R_ij is the exact triangular autocorrelation (piecewise cubic),
not E2's u-grid correlation; (2) the archimedean integral uses
Gauss-Legendre panels (base T=600, panel 0.25, 16-pt; refined
T=1200, panel 0.125, 20-pt as a convergence check), not E2's
0.02 rectangle grid to T=400. E2's negative deviations (e.g. 11a1
constrained min -0.008) were that grid's error; with the upgrades
the statistic sits at/above r_an and decreases monotonically, as
nested subspaces require. a_p uses the corrected machinery: brute
force at p=2 (E4 lesson), tangent-cone at bad odd primes, numpy
Legendre sums at good odd primes, cross-checked against brute
force for p <= 100 and every bad prime <= 1000.

Reference r_an values are inputs for the error computation, not
outputs: 11a1/37a1/389a1 from E1, 571a1 rank 0 (Phase 3),
5077a1 r_an = 3 NUMERICAL only (Phase 2), 245310bs8 analytic
rank 2 tabulated (Phase 9).
"""
import math

import numpy as np
from scipy.special import digamma

from bsd_e1_special_values import a_p_bad, disc_c4, primes_upto
from bsd_e4_sha_571a1 import a_p_bruteforce

W = 0.5
WINDOWS = (1.5, 2.5, 3.5, 4.5, 5.5)
NMAX = int(math.exp(2 * WINDOWS[-1])) + 2

CURVES = {
    "11a1": {"a": (0, -1, 1, -10, -20), "N": 11, "r_an": 0,
             "r_src": "E1"},
    "37a1": {"a": (0, 0, 1, -1, 0), "N": 37, "r_an": 1,
             "r_src": "E1"},
    "389a1": {"a": (0, 1, 1, -2, 0), "N": 389, "r_an": 2,
              "r_src": "E1"},
    "571a1": {"a": (0, -1, 1, -929, -10595), "N": 571, "r_an": 0,
              "r_src": "Phase 3 (L(E,1) != 0)"},
    "5077a1": {"a": (0, 0, 1, -7, 6), "N": 5077, "r_an": 3,
               "r_src": "Phase 2 NUMERICAL only"},
    "245310bs8": {"a": (1, 1, 1, -2143488860, -38197932575245),
                  "N": 245310, "r_an": 2,
                  "r_src": "Phase 9 tabulated analytic rank"},
}


def a_p_np(a, p, disc):
    """a_p: brute force at p=2, tangent cone at bad odd p,
    Legendre sum (residue table) at good odd p."""
    if p == 2:
        return a_p_bruteforce(a, p)
    if disc % p == 0:
        return a_p_bad(a, p)
    a1, a2, a3, a4, a6 = (v % p for v in a)
    x = np.arange(p, dtype=np.int64)
    x2 = (x * x) % p
    x3 = (x2 * x) % p
    F = (4 * ((x3 + a2 * x2 + a4 * x + a6) % p) + ((a1 * x + a3) % p) ** 2) % p
    isres = np.zeros(p, dtype=bool)
    i = np.arange(1, p // 2 + 1, dtype=np.int64)
    isres[(i * i) % p] = True
    return int(-np.where(F == 0, 0, np.where(isres[F], 1, -1)).sum())


def lambda_E(a, nmax):
    """Lambda_E(n) at prime powers; also returns a_p dict and the
    brute-force cross-check verdict."""
    disc, _ = disc_c4(a)
    lam = {}
    ap = {}
    for p in primes_upto(nmax):
        ap[p] = a_p_np(a, p, disc)
        pk, k = p, 1
        s_prev2, s_prev1 = 2, ap[p]
        while pk <= nmax:
            sk = ap[p] ** k if disc % p == 0 else s_prev1
            if sk:
                lam[pk] = sk * math.log(p)
            s_prev2, s_prev1 = s_prev1, ap[p] * s_prev1 - p * s_prev2
            pk *= p
            k += 1
    check = all(ap[p] == a_p_bruteforce(a, p)
                for p in primes_upto(100))
    check = check and all(ap[p] == a_p_bruteforce(a, p)
                          for p in primes_upto(1000) if disc % p == 0)
    return lam, ap, check


def tri_autocorr(s):
    """K(s) = int T(v) T(v-s) dv for the unit triangle of
    half-width W: piecewise cubic, support |s| < 2W."""
    s = np.abs(s)
    out = np.zeros_like(s)
    m1 = s <= W
    out[m1] = (2 * W / 3) - s[m1] ** 2 / W + s[m1] ** 3 / (2 * W * W)
    m2 = (s > W) & (s < 2 * W)
    out[m2] = (2 * W - s[m2]) ** 3 / (6 * W * W)
    return out


def prime_sums(lam):
    """S_d = sum_n (2 Lambda_E(n)/n) K(d - log n) on the difference
    grid d = -2*Lmax..2*Lmax step W. R_ij(log n) is a sum of K over
    centre-pair differences, so the prime part of G is built from
    S_d and per-window pair-difference counts."""
    Lmax = WINDOWS[-1]
    dgrid = np.arange(-2 * Lmax, 2 * Lmax + 1e-9, W)
    ns = np.array(sorted(lam), dtype=float)
    wts = np.array([2 * lam[int(n)] / n for n in ns])
    Kmat = tri_autocorr(dgrid[:, None] - np.log(ns)[None, :])
    return dgrid, ns, Kmat @ wts, Kmat, wts


def prime_part(centres, dgrid, ns, Kmat, wts):
    Lmax = centres[-1] + W
    keep = ns <= math.exp(2 * Lmax) + 2
    S = Kmat[:, keep] @ wts[keep]
    d_index = {round(float(d), 6): i for i, d in enumerate(dgrid)}
    m = len(centres)
    P = np.zeros((m, m))
    for i, x in enumerate(centres):
        cx = [0.0] if x == 0 else [-x, x]
        for j, y in enumerate(centres):
            cy = [0.0] if y == 0 else [-y, y]
            P[i, j] = sum(S[d_index[round(a - b, 6)]]
                          for a in cx for b in cy)
    return P


def fhat(t, x):
    out = np.empty_like(t)
    nz = t != 0
    base = 4 * np.sin(t[nz] * W / 2) ** 2 / (W * t[nz] ** 2)
    out[nz] = (1 if x == 0 else 2 * np.cos(t[nz] * x)) * base
    out[~nz] = W if x == 0 else 2 * W
    return out


def arch_setup(T, panel, npt):
    xg, wg = np.polynomial.legendre.leggauss(npt)
    ts, ws = [], []
    for lo in np.arange(0.0, T, panel):
        ts.append(lo + panel / 2 + panel / 2 * xg)
        ws.append(panel / 2 * wg)
    return np.concatenate(ts), np.concatenate(ws)


def arch_part(N, F, t, wt):
    dens = (math.log(N) - 2 * math.log(2 * math.pi)
            + 2 * np.real(digamma(1 + 1j * t))) / math.pi
    return (F * (dens * wt)) @ F.T


def constrained_min(G, centres):
    v = np.array([W if x == 0 else 2 * W for x in centres])
    return 1.0 / (v @ np.linalg.solve(G, v))


def main():
    print("E14 G3 uniformity scan -- NUMERICAL only (GRH(E) track)")
    print("BSD is OPEN; constrained min >= r_an is GRH(E)-conditional.")
    print("Error = constrained_min - r_an(reference input).\n")

    max_centres = [i * W for i in range(int(WINDOWS[-1] / W))]
    t_b, wt_b = arch_setup(600.0, 0.25, 16)
    t_r, wt_r = arch_setup(1200.0, 0.125, 20)
    F_b = np.array([fhat(t_b, x) for x in max_centres])
    F_r = np.array([fhat(t_r, x) for x in max_centres])

    errors = {}
    for name, cur in CURVES.items():
        lam, ap, check = lambda_E(cur["a"], NMAX)
        dgrid, ns, _, Kmat, wts = prime_sums(lam)
        print(f"== {name}  N={cur['N']} logN={math.log(cur['N']):.4f} "
              f"r_an={cur['r_an']} ({cur['r_src']})")
        print(f"   a_p brute-force cross-check (p<=100, bad p<=1000): {check}")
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
            errs.append(err)
            print(f"   L={L:.1f} dim={m} lambda_min={ev[0]:+.6e} "
                  f"constrained_min={cmin:.10f} err={err:+.6e} "
                  f"refined_delta={abs(cmin_r - cmin):.2e}")
        errors[name] = errs
        ratios = [errs[i] / errs[i + 1] for i in range(len(errs) - 1)]
        mono = all(errs[i] > errs[i + 1] for i in range(len(errs) - 1))
        print(f"   err ratios L->L+1: {[round(r, 2) for r in ratios]}; "
              f"strictly decreasing: {mono}\n")

    print("== Uniformity analysis (HEURISTIC fits, not theorems)")
    for i, L in enumerate(WINDOWS):
        worst = max(errors[k][i] for k in errors)
        wname = max(errors, key=lambda k: errors[k][i])
        print(f"   L={L:.1f}: max err over sample = {worst:.6e} ({wname})")
    print("   Ordering vs conductor: 571a1 (N=571) err exceeds 5077a1")
    print("   (N=5077) at L=1.5, 2.5, 3.5 -- error is not monotone in N;")
    print("   low-lying zero configuration, not N alone, drives small-L err.")

    rows = [(CURVES[k]["N"], L, errors[k][i])
            for k in CURVES for i, L in enumerate(WINDOWS)]
    A = np.array([[1.0, L, math.log(N)] for N, L, _ in rows])
    y = np.array([math.log(e) for _, _, e in rows])
    coef = np.linalg.lstsq(A, y, rcond=None)[0]
    resid = y - A @ coef
    worst_i = int(np.argmax(resid))
    print(f"\n   Least-squares fit log err = {coef[0]:.4f} "
          f"{coef[1]:+.4f}*L {coef[2]:+.4f}*logN")
    print(f"   RMSE(log) = {math.sqrt(float(np.mean(resid ** 2))):.4f}; "
          f"max underprediction x{math.exp(float(resid[worst_i])):.2f} "
          f"at N={rows[worst_i][0]}, L={rows[worst_i][1]}")
    print("   (Descriptive fit only: it underpredicts, so it is not an")
    print("    epsilon bound. Leave-one-curve-out underpredictions:")
    for held in CURVES:
        train = [(CURVES[k]["N"], L, errors[k][i])
                 for k in CURVES if k != held
                 for i, L in enumerate(WINDOWS)]
        At = np.array([[1.0, L, math.log(N)] for N, L, _ in train])
        yt = np.array([math.log(e) for _, _, e in train])
        ct = np.linalg.lstsq(At, yt, rcond=None)[0]
        N = CURVES[held]["N"]
        mx = max(errors[held][i]
                 / math.exp(ct[0] + ct[1] * L + ct[2] * math.log(N))
                 for i, L in enumerate(WINDOWS))
        print(f"     held out {held}: max actual/predicted = {mx:.2f}")

    print("\n   Sample envelopes epsilon = C*(logN)*exp(-a*L) "
          "(HEURISTIC, fitted to this sample):")
    for a_exp in (1.5, 2.0, 2.5):
        vals = [(e * math.exp(a_exp * L) / math.log(N), N, L)
                for N, L, e in rows]
        C, Nw, Lw = max(vals)
        C_train = max(e * math.exp(a_exp * L) / math.log(N)
                      for N, L, e in rows if L <= 4.5)
        hold = max(errors[k][-1]
                   / (C_train * math.log(CURVES[k]["N"])
                      * math.exp(-a_exp * WINDOWS[-1]))
                   for k in CURVES)
        print(f"     a={a_exp}: C_sample={C:.4f} (worst N={Nw}, L={Lw}); "
              f"C from L<=4.5 bounds L=5.5 with max ratio {hold:.4f}")
    print("\n   Reading: errors decrease monotonically on every curve and")
    print("   a loose (L,N)-envelope bounds the sample, but the tight")
    print("   log-linear fit fails leave-one-out (571a1 small-L outlier).")
    print("   G3 uniformity is consistent with this sample only as a")
    print("   loose upper-envelope claim; no epsilon here is proved, and")
    print("   an untested curve could violate any fitted envelope.")
    print("   NUMERICAL either way; nothing here bounds rank.")


if __name__ == "__main__":
    main()
