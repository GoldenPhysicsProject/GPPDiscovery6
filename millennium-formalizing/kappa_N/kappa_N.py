#!/usr/bin/env python3
"""
kappa_N diagnostic: is Weil positivity gapless?

Weil quadratic form (Guinand-Weil explicit formula). For real even g,
Q(g) = W(f), f = autocorrelation of g, hat f(t) = |hat g(t)|^2,
hat g(t) = int g(x) e^{itx} dx, and

  Q(g) = 2*hat g(i/2)^2                                   [pole]
         + (1/pi) int_0^inf |hat g(t)|^2 Psi(t) dt        [archimedean]
         - 2 sum_{n>=2} Lambda(n)/sqrt(n) f(log n)        [primes]

  Psi(t) = Re psi(1/4 + it/2) - log(pi),  psi = digamma,
  f(u)   = int g(x) g(x-u) dx.

Spectrally (if RH) Q(g) = sum_gamma |hat g(gamma)|^2 >= 0.
Everything below is computed from the arithmetic side only
(pole + archimedean + primes); zeros are used once, at the end,
as an independent validation of two diagonal entries.

Part A: window basis. g_j(x) = cos(a_j x) on [-L, L], 0 else,
  a_j = (j+1/2) pi / L, j = 0..N-1.  L2 Gram is L*I.
  Pole-killed subspace: hat g(i/2) = int g(x) cosh(x/2) dx = 0
  (one linear constraint, projected out exactly).
  kappa_N(L) = min Q(g)/||g||_2^2 over pole-killed span.
  hat g_j(t) = (-1)^j cos(tL) (-2 a_j)/(t^2 - a_j^2).
  Prime sum is finite: f(u)=0 for u>2L, so n <= exp(2L).
  Archimedean integral: Simpson, t in [0,4000], h=0.02
  (tail/resolution checked in output).

Part B: packet basis. g_j(x) = exp(-x^2/(2 sigma^2)) cos(Omega_j x),
  sigma=0.25, Omega_j = 20+4j.  kappa_corr(N) = smallest eigenvalue
  of the correlation Gram G_ij = B(g_i,g_j)/sqrt(B_ii B_jj),
  B = polarization of Q.  Also kappa_L2 = min Q(g)/||g||^2 (control).
  Prime sum truncated at log n <= 14 sigma (Gaussian tail ~e^-49).

Numerical evidence only. No claim about RH.
"""
import numpy as np
from scipy.special import digamma

def lam_table(nmax):
    sieve = np.ones(nmax + 1, bool); sieve[:2] = False
    for i in range(2, int(nmax**0.5) + 1):
        if sieve[i]: sieve[i*i::i] = False
    lam = np.zeros(nmax + 1)
    for p in np.nonzero(sieve)[0]:
        pk = int(p)
        while pk <= nmax:
            lam[pk] = np.log(p)
            if pk > nmax // p: break
            pk *= p
    return lam

def simpson_grid(T, h):
    M = int(round(T / h)) + 1
    if M % 2 == 0: M += 1
    t = np.linspace(0, T, M); hh = t[1] - t[0]
    w = np.ones(M); w[1:-1:2] = 4; w[2:-1:2] = 2; w *= hh / 3
    return t, w

# ---------------- Part A ----------------
T_A, H_A = 4000.0, 0.02
tA, wA = simpson_grid(T_A, H_A)
PsiA = np.real(digamma(0.25 + 0.5j * tA)) - np.log(np.pi)

def Q_cosine(L, N):
    a = (np.arange(N) + 0.5) * np.pi / L
    sgn = (-1.0) ** np.arange(N)
    H = sgn[None, :] * np.cos(tA[:, None] * L) * (-2 * a[None, :]) / (tA[:, None]**2 - a[None, :]**2)
    Q = (H * (wA * PsiA / np.pi)[:, None]).T @ H
    hp = 2 * a * sgn * np.cosh(L / 2) / (a**2 + 0.25)   # hat g_j(i/2)
    Q += 2 * np.outer(hp, hp)
    nmax = int(np.exp(2 * L)) + 1; lam = lam_table(nmax)
    for n in range(2, nmax + 1):
        if lam[n] == 0: continue
        u = np.log(n)
        if u >= 2 * L: continue
        lo, hi = -L + u, L
        A, B = a[:, None], a[None, :]; d, s = A - B, A + B
        term1 = np.where(np.abs(d) < 1e-12, (hi - lo) * np.cos(B * u),
                         (np.sin(d * hi + B * u) - np.sin(d * lo + B * u)) / np.where(np.abs(d) < 1e-12, 1, d))
        term2 = (np.sin(s * hi - B * u) - np.sin(s * lo - B * u)) / s
        F = 0.5 * (term1 + term2)          # F_jk = int g_j(x) g_k(x-u) dx
        Q -= lam[n] / np.sqrt(n) * (F + F.T)
    return (Q + Q.T) / 2, hp

def kappa_cosine(L, N):
    Q, hp = Q_cosine(L, N)
    _, _, Vt = np.linalg.svd(hp[None, :]); Z = Vt[1:].T   # pole-killed basis
    return np.linalg.eigvalsh(Z.T @ Q @ Z / L)[0], np.linalg.eigvalsh(Q / L)[0], Q

print("Part A: pole-killed cosine window basis, kappa_N(L) = min Q(g)/||g||^2")
print(f"{'L':>5} {'N':>4} {'kappa_N(L)':>14} {'kappa_full(no pole-kill)':>24}")
plateau = {}
for L in [0.4, 0.5, 0.6, 0.7]:
    for N in [4, 6, 8, 12, 16, 24, 32]:
        k, kf, _ = kappa_cosine(L, N)
        print(f"{L:5.2f} {N:4d} {k:14.6e} {kf:24.6e}")
        plateau[L] = k
print("plateau (N=32) ratios:", {L: plateau[L] for L in plateau})

# resolution / tail check at the stiffest point
print("\nResolution check, L=0.6 N=32 (vary archimedean quadrature):")
for T, h in [(1000.0, 0.01), (2000.0, 0.01), (4000.0, 0.02), (4000.0, 0.01)]:
    tA, wA = simpson_grid(T, h)
    PsiA = np.real(digamma(0.25 + 0.5j * tA)) - np.log(np.pi)
    k, _, _ = kappa_cosine(0.6, 32)
    print(f"  T={T:6.0f} h={h:.3f}  kappa={k:.10e}")
tA, wA = simpson_grid(T_A, H_A)
PsiA = np.real(digamma(0.25 + 0.5j * tA)) - np.log(np.pi)

# ---------------- Part B ----------------
def gram_packet(sigma, Omegas):
    Om = np.array(Omegas, float)
    T = Om.max() + 80.0
    t, w = simpson_grid(T, 0.005)
    H = sigma * np.sqrt(2 * np.pi) / 2 * (
        np.exp(-sigma**2 * (t[:, None] - Om[None, :])**2 / 2)
        + np.exp(-sigma**2 * (t[:, None] + Om[None, :])**2 / 2))
    Psi = np.real(digamma(0.25 + 0.5j * t)) - np.log(np.pi)
    Q = (H * (w * Psi / np.pi)[:, None]).T @ H
    hp = sigma * np.sqrt(2 * np.pi) * np.exp(-sigma**2 * (Om**2 - 0.25) / 2) * np.cos(sigma**2 * Om / 2)
    Q += 2 * np.outer(hp, hp)
    nmax = int(np.exp(14 * sigma)) + 1; lam = lam_table(nmax)
    ns = np.arange(2, nmax + 1); coef = lam[ns] / np.sqrt(ns); u = np.log(ns)
    C = np.zeros_like(t)
    for s in range(0, len(ns), 512):
        C += np.cos(np.outer(t, u[s:s+512])) @ coef[s:s+512]
    Q -= 2 * (H * (w * C / np.pi)[:, None]).T @ H
    Q = (Q + Q.T) / 2
    D, S = Om[:, None] - Om[None, :], Om[:, None] + Om[None, :]
    Mx = sigma * np.sqrt(np.pi) / 2 * (np.exp(-sigma**2 * D**2 / 4) + np.exp(-sigma**2 * S**2 / 4))
    return Q, Mx

print("\nPart B: Gaussian packets sigma=0.25, Omega_j=20+4j")
print(f"{'N':>4} {'Omega_max':>10} {'kappa_corr':>14} {'kappa_L2(control)':>18}")
for N in [2, 4, 6, 8, 12, 16, 24]:
    Q, Mx = gram_packet(0.25, [20 + 4 * j for j in range(N)])
    d = np.sqrt(np.diag(Q)); G = Q / np.outer(d, d)
    Lc = np.linalg.cholesky(Mx)
    A = np.linalg.solve(Lc, np.linalg.solve(Lc, Q).T).T; A = (A + A.T) / 2
    print(f"{N:4d} {20+4*(N-1):10d} {np.linalg.eigvalsh(G)[0]:14.6e} {np.linalg.eigvalsh(A)[0]:18.6e}")

# ---------------- validation vs zeros (diagonal only) ----------------
print("\nValidation: Q(g_j,g_j) arithmetic side vs sum_gamma |hat g_j(gamma)|^2")
print("(first 100 zero pairs, mpmath zetazero; tail beyond gamma_100 ~1e-6)")
import mpmath as mp
zeros = [float(mp.im(mp.zetazero(i))) for i in range(1, 101)]
L = 0.5; _, _, Q = kappa_cosine(L, 8)
for j in [0, 3]:
    a = (j + 0.5) * np.pi / L
    hat = lambda t: (-1)**j * np.cos(t * L) * (-2 * a) / (t**2 - a**2)
    spec = 2 * sum(hat(g)**2 for g in zeros)
    print(f"  j={j}: arithmetic={Q[j,j]:.10f}  spectral(100 pairs)={spec:.10f}  diff={Q[j,j]-spec:.3e}")
