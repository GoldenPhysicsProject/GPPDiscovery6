#!/usr/bin/env python3
"""E24: central jet Gram candidates from L-data (Phase 24).

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.

PRE-REGISTERED FORMULAS (fixed before computing; no fitting):
Let Lambda(s) = N^{s/2} (2 pi)^{-s} Gamma(s) L(E,s), r = r_an,
c_m = Lambda^{(m)}(1)/m!  (Taylor coefficients at s = 1).
Jet space J_E has coordinates k = 0..r-1 (jet functionals at s=1).

Candidate J0 (unshifted Taylor Hankel):  G0[j,k] = c_{j+k}.
Candidate J1 (shifted Taylor Hankel):    G1[j,k] = c_{j+k+r}.
Candidate J2 (spectral-moment Hankel):   G2[j,k] = mu_{j+k}, where
  d_m = Taylor coefficients of A'/A at u=0 for A(u)=Lambda(1+u)/u^r
        (so Lambda'/Lambda = r/u + sum d_m u^m),
  mu_k = (-1)^k d_{2k+1}.
Hadamard derivation: d_{2k+1} = a_{2k+1} + e_{2k+1} with gamma
part a_m = psi^{(m)}(1)/m! = zeta(m+1) for odd m, and L-part
e_{2k+1} = (-1)^k mu_k - zeta(2k+2) (nontrivial zero pairs plus
trivial zeros at 0,-1,-2,...), so d_{2k+1} = (-1)^k mu_k with
mu_k = sum_{gamma != 0} gamma^{-2k-2} under GRH(E). G2 is then
a moment matrix of a positive measure. (An earlier draft of
this script used mu_k = (-1)^k (d_{2k+1}-a_{2k+1})/2, which
mis-subtracts the gamma part; the identity above is forced by
Hadamard, not fitted. The literal draft values are printed as
J2-lit for the record.)

Falsifier (pre-registered): a candidate jet Gram must be positive
definite (necessary for pairing identity (c') with Neron-Tate).
Any non-positive eigenvalue kills that candidate as a universal
L-data formula. Positive-definiteness alone is machinery: it does
not supply Phi, containment, or the determinant identity.

Curves: 389a1 (r=2), 433a1 (r=2), 245310bs8 (r=2), 5077a1 (r=3,
r_an=3 numerical only). a_n via bsd_e4_sha_571a1.a_n_table_fixed
(brute-force a_2). Lambda via the incomplete-gamma series of E3;
Taylor coefficients by Cauchy trapezoid on |u| = 0.25 (48 points),
A'/A coefficients by exact series division from A's coefficients.
"""
import numpy as np
import mpmath as mp

from bsd_e4_sha_571a1 import a_n_table_fixed

mp.mp.dps = 25

CURVES = {
    "389a1": {"a": (0, 1, 1, -2, 0), "N": 389, "w": +1, "r": 2},
    "433a1": {"a": (1, 0, 0, 0, 1), "N": 433, "w": +1, "r": 2},
    "245310bs8": {"a": (1, 1, 1, -2143488860, -38197932575245),
                  "N": 245310, "w": +1, "r": 2},
    "5077a1": {"a": (0, 0, 1, -7, 6), "N": 5077, "w": -1, "r": 3},
}

NCIRC = 48
RADIUS = mp.mpf("0.25")


def make_lambda(an, N, w):
    sqN = mp.sqrt(N)
    terms = []
    for n in range(1, len(an)):
        if an[n] == 0:
            continue
        x = 2 * mp.pi * n / sqN
        if x > 35:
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


def taylor_coeffs(Lambda, r, mmax):
    """c_m for m<=mmax and A-coefficients alpha_j (A(u)=Lambda(1+u)/u^r)
    for j<=mmax, by Cauchy trapezoid on |u|=RADIUS."""
    vals = []
    for j in range(NCIRC):
        u = RADIUS * mp.e ** (2 * mp.pi * mp.j * j / NCIRC)
        vals.append((u, Lambda(1 + u)))
    # trapezoid: c_m = (1/NCIRC) sum_j f(u_j) u_j^{-m}
    c = [sum(v * u ** (-m) for u, v in vals) / NCIRC for m in range(mmax + 1)]
    alpha = [c[r + j] for j in range(mmax + 1 - r)]
    return c, alpha


def logderiv_coeffs(alpha, mmax):
    """d_m for A'/A from A(u) = sum alpha_j u^j, by series division."""
    # A' coefficients: (j+1) alpha_{j+1}; solve A * D = A'
    d = []
    for m in range(mmax + 1):
        rhs = (m + 1) * alpha[m + 1]
        s = rhs - sum(alpha[m - k] * d[k] for k in range(m))
        d.append(s / alpha[0])
    return d


def eigs(mat):
    return np.linalg.eigvalsh(np.array([[float(mp.re(v)) for v in row]
                                         for row in mat]))


def hankel(coeffs, r, shift):
    return [[coeffs[j + k + shift] for k in range(r)] for j in range(r)]


def main():
    print("E24 central jet Gram candidates -- NUMERICAL only", flush=True)
    print("BSD is OPEN; positive-definiteness is necessary, not sufficient.\n",
          flush=True)
    for name, cur in CURVES.items():
        a, N, w, r = cur["a"], cur["N"], cur["w"], cur["r"]
        nmax = int(8 * mp.sqrt(N)) + 500
        an, _ = a_n_table_fixed(a, nmax)
        Lambda = make_lambda(an, N, w)
        print(f"== {name}  N={N} w={w:+d} r={r}  nmax={nmax}", flush=True)

        mmax = 5 * r  # enough for c up to 3r-2 and alpha up to 4r-2
        c, alpha = taylor_coeffs(Lambda, r, mmax)
        print("  c_m:", {m: mp.nstr(c[m], 8) for m in range(3 * r - 1)},
              flush=True)
        print(f"  max |Im c_m| (m<=3r-2): "
              f"{mp.nstr(max(abs(mp.im(c[m])) for m in range(3 * r - 1)), 3)}",
              flush=True)

        G0 = hankel(c, r, 0)
        G1 = hankel(c, r, r)
        for label, G in (("J0 unshifted Hankel", G0), ("J1 shifted Hankel", G1)):
            ev = eigs(G)
            print(f"  {label}: eigs={np.array2string(ev, precision=6)} "
                  f"PD={bool(np.all(ev > 0))}", flush=True)

        d = logderiv_coeffs(alpha, 4 * r - 3)
        mu = []
        mu_lit = []
        for k in range(2 * r - 1):
            m = 2 * k + 1
            mu.append((-1) ** k * d[m])
            a_m = mp.polygamma(m, 1) / mp.factorial(m)
            mu_lit.append((-1) ** k * (d[m] - a_m) / 2)
        print("  mu_k:", {k: mp.nstr(mu[k], 8) for k in range(len(mu))},
              flush=True)
        G2 = hankel(mu, r, 0)
        ev2 = eigs(G2)
        print(f"  J2 moment Hankel: eigs={np.array2string(ev2, precision=6)} "
              f"PD={bool(np.all(ev2 > 0))}", flush=True)
        ev2l = eigs(hankel(mu_lit, r, 0))
        print(f"  J2-lit (mis-subtracted draft): "
              f"eigs={np.array2string(ev2l, precision=6)} "
              f"PD={bool(np.all(ev2l > 0))}", flush=True)
        print(flush=True)


if __name__ == "__main__":
    main()
