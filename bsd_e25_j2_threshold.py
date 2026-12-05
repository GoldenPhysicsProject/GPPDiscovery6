#!/usr/bin/env python3
"""E25: J2 positive-definiteness threshold for an off-line quartet.

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.

Question (Phase 25): J2 (spectral-moment Hankel, Phase 24) is
positive definite at every size iff all zeros of L(E,s) lie on
Re(s)=1 (moment/Hamburger argument, memo). Positive-definiteness
at size r_an alone is strictly weaker. This script quantifies the
weakness: insert ONE off-line quartet {1+-delta+-i gamma} into a
moment sequence and find the smallest Hankel size n* at which a
negative eigenvalue appears, as a function of delta.

Quartet contribution (derived in memo): with u = s-1, the quartet
u in {+-delta +- i gamma} contributes to mu_k = (-1)^k d_{2k+1}
the amount  4 (gamma^2+delta^2)^{-(k+1)} cos(2(k+1) alpha),
alpha = atan(delta/gamma) -- an on-line pair's contribution with
an oscillatory factor, i.e. complex atoms at x = e^{+-2i alpha} /
(gamma^2+delta^2) in the moment variable x = gamma^{-2}.

Model A (pure): mu_k = 2 x^{k+1} + 4 x_q^{k+1} cos(2(k+1) alpha),
one on-line pair plus one quartet at the same gamma (x = 1/gamma^2,
x_q = 1/(gamma^2+delta^2)). Hankel H_n = D M_n D with
M_ij = 2 + 4 (x_q/x)^{i+j+1} cos(2(i+j+1) alpha) up to the
congruence D = diag(x^{i+1/2}); PD(H_n) iff PD(M_n). We use the
exact M with the (x_q/x) factor included via alpha only through
cos and the ratio rho = gamma^2/(gamma^2+delta^2) = cos^2(alpha):
M_ij = 2 + 4 rho^{i+j+1} cos(2(i+j+1) alpha).

Model B (realistic background): mu_k of 389a1 computed from
Lambda'/Lambda Laurent coefficients (Phase 24 method, Cauchy
trapezoid, 256 points, dps 50), plus one quartet at gamma = 3.0
with delta in a grid. Threshold n*(delta) = smallest n <= 16 with
lambda_min(H_n) < 0 (mpmath eigsy, dps 40). Unperturbed control
printed too.

Pre-registered: gamma = 3.0, delta grid below, no fitting.
"""
import mpmath as mp
import numpy as np

from bsd_e4_sha_571a1 import a_n_table_fixed

mp.mp.dps = 50

# ---------- Model A ----------
print("Model A: one on-line pair + one quartet at same gamma")
print("delta/gamma   alpha        n* (first n with lambda_min<0)   lambda_min at n=2,3")
for ratio in [0.01, 0.02, 0.05, 0.1, 0.2, 0.3, 0.5, 0.8]:
    alpha = np.arctan(ratio)
    rho = np.cos(alpha) ** 2
    lam = {}
    nstar = None
    for n in range(1, 41):
        M = np.array([[2 + 4 * rho ** (i + j + 1) * np.cos(2 * (i + j + 1) * alpha)
                       for j in range(n)] for i in range(n)])
        ev = np.linalg.eigvalsh(M)[0]
        lam[n] = ev
        if ev < -1e-10 and nstar is None:
            nstar = n
            break
    print(f"{ratio:8.2f}   {alpha:.6f}   n*={nstar}   lam2={lam.get(2, float('nan')):.3e} lam3={lam.get(3, float('nan')):.3e}")

# ---------- Model B ----------
def make_lambda(an, N, w):
    sqN = mp.sqrt(N)
    def Lam(s):
        # incomplete-gamma series (E3 method)
        tot = mp.mpf(0)
        n = 1
        while True:
            term = an[n] * mp.gammainc(s, 2 * mp.pi * n / sqN) / (2 * mp.pi * n / sqN) ** s
            tot += term
            if n > 30 and abs(term) < mp.mpf(10) ** -45:
                break
            n += 1
        return tot  # = Lambda(s) up to the standard factor; ratios A'/A unaffected by constant? No:
    return Lam

# Use Phase 24's exact Lambda construction instead: import it.
from bsd_e24_jet_gram import make_lambda as make_lambda24, CURVES

def make_lambda_hi(an, N, w, xcut=80):
    # Phase 24 construction with the x>35 tail cut raised: the cut
    # leaves ~e^-35 ~ 6e-16 absolute error, which swamps mu_k for
    # k >= 8 and fakes negative Hankel eigenvalues at n >= 6.
    sqN = mp.sqrt(N)
    terms = []
    for n in range(1, len(an)):
        if an[n] == 0:
            continue
        x = 2 * mp.pi * n / sqN
        if x > xcut:
            continue
        terms.append((mp.mpf(an[n]), x))
    def Lambda(s):
        total = mp.mpc(0)
        for a_n, x in terms:
            g1 = x ** (-s) * mp.gammainc(s, x, mp.inf)
            g2 = x ** (s - 2) * mp.gammainc(2 - s, x, mp.inf)
            total += a_n * (g1 + w * g2)
        return total
    return Lambda


def mu_sequence(label, kmax):
    import bsd_e24_jet_gram as e24
    e24.NCIRC = 128
    mp.mp.dps = 60
    cfg = CURVES[label]
    nmax = int(8 * mp.sqrt(cfg["N"])) + 500
    an, _ = a_n_table_fixed(cfg["a"], nmax)
    Lam = make_lambda_hi(an, cfg["N"], cfg["w"])
    r = cfg["r"]
    mmax = 2 * kmax + 4
    c, alpha = e24.taylor_coeffs(Lam, r, mmax)
    d = e24.logderiv_coeffs(alpha, 2 * kmax + 1)
    mu = [((-1) ** k) * mp.re(d[2 * k + 1]) for k in range(kmax + 1)]
    return mu

print()
print("Model B: 389a1 moments + one quartet at gamma=3.0")
mu = mu_sequence("389a1", 20)
print("mu_0..2 =", [mp.nstr(x, 10) for x in mu[:3]], "(Phase 24: 0.81409522, 0.039162225, 0.0038967354)")

def lam_min_hankel(mu_seq, n):
    mp.mp.dps = 40
    H = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            H[i, j] = mu_seq[i + j]
    ev = mp.eigsy(H, eigvals_only=True)
    return min(ev)

print("control (no quartet): lambda_min(H_n) for n=2..8:")
for n in range(2, 9):
    print(f"  n={n}: {mp.nstr(lam_min_hankel(mu, n), 6)}")

gamma = mp.mpf("3.0")
for delta in ["0.01", "0.05", "0.1", "0.2", "0.3", "0.4", "0.49"]:
    dlt = mp.mpf(delta)
    alpha = mp.atan(dlt / gamma)
    pert = [mu[k] + 4 * (gamma ** 2 + dlt ** 2) ** (-(k + 1)) * mp.cos(2 * (k + 1) * alpha)
            for k in range(21)]
    nstar = None
    lams = {}
    for n in range(2, 17):
        lm = lam_min_hankel(pert, n)
        lams[n] = lm
        if lm < 0 and nstar is None:
            nstar = n
            break
    print(f"delta={delta}: n*={nstar}  lambda_min at n=2: {mp.nstr(lams.get(2, mp.nan), 6)}"
          + (f", at n*: {mp.nstr(lams[nstar], 6)}" if nstar else ""))
