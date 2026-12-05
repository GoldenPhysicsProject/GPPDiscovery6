#!/usr/bin/env python3
"""E18: archimedean-placement variant of bump spectral assignment on 245310bs8.

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.

Phase 13 left G1's spectral assignment undefined: the bump route
f_P(t) = sum_p lambda_p(P) phi(t - log p) has kernel
K(p,q) = Q_E(phi_p, phi_q) depending on the arbitrary bump phi, so
the pairing identity (c) of bsd_identity_track_memo.md section 2
cannot run until one phi is fixed. This script fixes ONE phi and
runs the falsifier.

PRE-REGISTRATION (stated before computing; no fitting to NT values):
  phi(u) = max(0, 1 - |u|/W), even triangular bump, W = 0.5
  (the E2 half-width, chosen for continuity with the validated E2
  machinery, not tuned against the NT Gram matrix).
  f_P(t) = lambda_inf(P) phi(t) + sum over FINITE places p of
  lambda_p(P) phi(t - log p): the archimedean local height is
  placed as a bump at t = 0 (place key 1, log 1 = 0), same phi.
  lambda_p, lambda_inf from E12 unchanged. Phase 17 killed the
  finite-places-only variant; this is the ONE pre-registered
  archimedean-placement variant.
  Match tolerance: max |B - NT| <= 1e-6 absolute (quadrature-limited;
  an exact identity would have to hold to the Tate tail ~1e-29, so
  1e-6 is generous to the candidate). Mismatch beyond tolerance
  kills this phi-family's pairing identity (c). A match would
  support (c) for this phi only and would still be machinery,
  not containment (d).

Q_E is the E2 explicit-formula form, generalised to non-even real
test functions by polarisation:
  B(f,g) = (1/pi) int_0^inf Re(fhat conj(ghat)) dens dt
           - sum_n (2 Lambda_E(n)/n) * (R_fg(u_n) + R_fg(-u_n))/2,
  dens = (log N - 2 log(2pi) + 2 Re psi(1+it)) / (2pi), u_n = log n,
  R_fg(u) = sum_{p,q} lambda_p mu_q R_phi(u - (log p - log q)),
  R_phi the triangular-bump autocorrelation (closed form).
Validation: Q_E of the single bump at 0 must reproduce the E2
Gram diagonal at centre 0 for this curve's (a, N).
"""
import importlib.util
import math
import os

import mpmath as mp
import numpy as np
from scipy.special import digamma

mp.mp.dps = 50

_here = os.path.dirname(os.path.abspath(__file__))


def _load(name, fname):
    spec = importlib.util.spec_from_file_location(name, os.path.join(_here, fname))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


e12 = _load("e12", "bsd_e12_local_heights_245310bs8.py")
e2 = _load("e2", "bsd_e2_gram_forms.py")

# ---- pre-registered bump ----
W = 0.5
TOL = 1e-6

A = [1, 1, 1, -2143488860, -38197932575245]  # 245310bs8 minimal model (E12)
NCOND = 245310
NT_GRAM = np.array([[8.15287560000968, -3.70199007532019],
                    [-3.70199007532019, 14.8777721111204]])


def phihat(t):
    out = np.empty_like(t)
    nz = t != 0
    out[nz] = 4 * np.sin(t[nz] * W / 2) ** 2 / (W * t[nz] ** 2)
    out[~nz] = W
    return out


def R_phi(u):
    """Autocorrelation of the triangular bump, closed form."""
    u = abs(u)
    if u >= 2 * W:
        return 0.0
    x = u / W
    if x <= 1.0:
        return (2 * W / 3) * (1 - 1.5 * x * x + 0.75 * x ** 3)
    return (W / 6) * (2 - x) ** 3


# ---- t-grid for the archimedean integral ----
T = np.arange(0.0, 2000.0, 0.005)
DENS = (math.log(NCOND) - 2 * math.log(2 * math.pi)
        + 2 * np.real(digamma(1 + 1j * T))) / (2 * math.pi)
PH = phihat(T)
LAM = e2.lambda_E(A, 400)  # Lambda_E(n), n <= 400 (R support kills n > ~60)


def fhat_of(coeffs):
    """coeffs: dict p -> lambda_p (float). Returns fhat on the T grid."""
    s = np.zeros(len(T), dtype=complex)
    for p, c in coeffs.items():
        s += c * np.exp(1j * T * math.log(p))
    return PH * s


def R_fg(coeffs_f, coeffs_g, u):
    tot = 0.0
    for p, cf in coeffs_f.items():
        for q, cg in coeffs_g.items():
            tot += cf * cg * R_phi(u - (math.log(p) - math.log(q)))
    return tot


def B(coeffs_f, coeffs_g):
    fh, gh = fhat_of(coeffs_f), fhat_of(coeffs_g)
    arch = np.trapz(np.real(fh * np.conj(gh)) * DENS, T) * 2  # double half-line
    prime = 0.0
    for n, ln in LAM.items():
        u = math.log(n)
        prime += 2 * ln / n * 0.5 * (R_fg(coeffs_f, coeffs_g, u)
                                      + R_fg(coeffs_f, coeffs_g, -u))
    return arch - prime


def finite_coeffs(P, bad):
    _, detail = e12.finite_local_heights(P, bad)
    c = {p: float(lam) for p, lam, _ in detail if lam != 0}
    li, _ = e12.lambda_inf(P)
    c[1] = float(li)  # archimedean bump at t = log 1 = 0
    return c


def bad_primes():
    disc = e12.discriminant()
    bad, dd, p = {}, abs(disc), 2
    while p * p <= dd:
        if dd % p == 0:
            k = 0
            while dd % p == 0:
                dd //= p
                k += 1
            bad[p] = k
        p += 1
    if dd > 1:
        bad[dd] = 1
    return bad


def main():
    print("E18 archimedean-placement bump assignment -- NUMERICAL only")
    print("BSD is OPEN; this tests pairing identity (c) for one fixed phi,")
    print("not containment (d). No BSD progress is claimed.\n")
    print(f"PRE-REGISTERED phi: triangular bump W={W}; lambda_inf bump at t=0 plus finite places; "
          f"tolerance {TOL:g}\n")

    # validation against E2 machinery
    curve = {"a": A, "N": NCOND}
    g_e2 = e2.gram(curve, [0.0])[0, 0]
    g_here = B({1: 1.0}, {1: 1.0})  # single bump at log 1 = 0
    print(f"validation Q_E(single bump at 0): here {g_here:.12f}  "
          f"E2 {g_e2:.12f}  diff {abs(g_here - g_e2):.3e}\n")

    bad = bad_primes()
    P1, P2 = e12.P1, e12.P2
    P12 = e12.add(P1, P2)
    P2x = e12.add(P1, P1)
    c1, c2 = finite_coeffs(P1, bad), finite_coeffs(P2, bad)
    c12, c2x = finite_coeffs(P12, bad), finite_coeffs(P2x, bad)
    for name, c in (("P1", c1), ("P2", c2), ("P1+P2", c12), ("2P1", c2x)):
        print(f"coeffs {name}: " + ", ".join(f"p={p}:{v:.9f}" for p, v in sorted(c.items())))
    print()

    places = sorted(set(c1) | set(c2))
    K = np.array([[B({p: 1.0}, {q: 1.0}) for q in places] for p in places])
    print("kernel K(p,q) = Q_E(phi_p, phi_q) over places", places)
    for row in K:
        print("  " + " ".join(f"{v:+.9f}" for v in row))
    print()

    G = np.array([[B(c1, c1), B(c1, c2)], [B(c2, c1), B(c2, c2)]])
    print("Gram B(f_Pi, f_Pj):")
    for row in G:
        print("  " + " ".join(f"{v:+.12f}" for v in row))
    print("NT Gram (Phase 11):")
    for row in NT_GRAM:
        print("  " + " ".join(f"{v:+.12f}" for v in row))
    diff = G - NT_GRAM
    print("diff:")
    for row in diff:
        print("  " + " ".join(f"{v:+.12f}" for v in row))
    print(f"max |diff| = {np.max(np.abs(diff)):.6e}  tolerance {TOL:g}")
    print("VERDICT (c) for this phi:", "MATCH" if np.max(np.abs(diff)) <= TOL else "MISMATCH")
    print()

    print("bilinearity witnesses (lambda_p is quadratic, so f_P is not")
    print("linear in P; a bilinear B composed with quadratic f_P need not")
    print("be bilinear in P):")
    b22 = B(c2x, c2)
    print(f"  B(f_2P1, f_P2) = {b22:+.12f}   2*B(f_P1, f_P2) = {2 * G[0, 1]:+.12f}"
          f"   diff {b22 - 2 * G[0, 1]:+.6e}")
    b22d = B(c2x, c2x)
    print(f"  B(f_2P1, f_2P1) = {b22d:+.12f}   4*B(f_P1, f_P1) = {4 * G[0, 0]:+.12f}"
          f"   diff {b22d - 4 * G[0, 0]:+.6e}")
    b12 = B(c12, c2)
    print(f"  B(f_P1+P2, f_P2) = {b12:+.12f}   B(f_P1,f_P2)+B(f_P2,f_P2) = "
          f"{G[0, 1] + G[1, 1]:+.12f}   diff {b12 - (G[0, 1] + G[1, 1]):+.6e}")
    print()
    print("NT reference: <2P1,P2>_NT =", f"{2 * NT_GRAM[0, 1]:+.12f}",
          " <P1+P2,P2>_NT =", f"{NT_GRAM[0, 1] + NT_GRAM[1, 1]:+.12f}")


if __name__ == "__main__":
    main()
