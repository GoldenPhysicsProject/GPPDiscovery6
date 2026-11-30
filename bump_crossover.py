#!/usr/bin/env python3
"""Bump-width crossover for the {1,2,4} reading-A Gram.

Reproduces the crossover numbers filed in T_LAMBDA_CROSS_SECTOR.md
("Bump-width crossover" section).  Self-contained: depends only on
mpmath (and numpy, used solely for Gauss-Legendre nodes).

Model (sector/bump abstraction, reading A: G_24 carries w_lambda(2)):

  Gaussian bump   phi_eps(x) = (pi eps^2)^(-1/4) exp(-x^2/(2 eps^2))
  autocorrelation A_phi(t)   = exp(-t^2/(4 eps^2))
  alpha(eps)      = (int phi_eps)^2 = 2 sqrt(pi) eps
  modulation      m_lambda(t) = 2 cos^2(lambda t)
  g_eps           = A_phi * m_lambda

  D_lambda(eps) = W(g_eps)                     (literal bump diagonal)
  K_2 = w_lambda(2) [ alpha * 5 sqrt(2)/3 - sqrt(2) log 2 ]
  K_4 = w_lambda(4) [ alpha * 59/15       - log 2 ]
  w_lambda(k) = 2 cos^2(lambda log k)

  G = [[D, K2, K4], [K2, D, K2], [K4, K2, D]]
  lambda_min(G) = min(D - K4,
                      D + K4/2 - sqrt(K4^2/4 + 2 K2^2))

D_lambda(eps) is evaluated from the full Weil formula

  D = P + (1/pi) int_0^inf ghat(r) Re psi(1/4 + i r/2) dr
        - 2 log pi - 2 sum_n Lambda(n)/sqrt(n) g_eps(log n),

  ghat(r) = alpha [ exp(-(eps r)^2)
                    + (1/2) exp(-(eps (r - 2 lambda))^2)
                    + (1/2) exp(-(eps (r + 2 lambda))^2) ],
  P = 4 sqrt(pi) eps [ exp(eps^2/4)
                        + exp(eps^2 (1/4 - 4 lambda^2))
                          cos(2 lambda eps^2) ].

The archimedean integral is computed after the substitution r = u/eps
by 300-point Gauss-Legendre quadrature on u in [0, 10] (the Gaussian
factor is below exp(-90) at the right endpoint), and is cross-checked
against mpmath's adaptive quadrature at the reported roots.

Labels: model-internal finite-sector computation.  Finite PSD here
does not prove MI(lambda), ARP, or RH.
"""

import numpy as np
import mpmath as mp

mp.mp.dps = 30

LOG2 = mp.log(2)
SQRT2 = mp.sqrt(2)

# ---------------------------------------------------------------------------
# Gauss-Legendre nodes for the archimedean integral (r = u/eps, u in [0, 10])
# ---------------------------------------------------------------------------
_GL_X, _GL_W = np.polynomial.legendre.leggauss(300)
_U_MAX = mp.mpf(10)
_GL_NODES = [mp.mpf(str((x + 1) * 5)) for x in _GL_X]        # (x+1)*U/2
_GL_WEIGHTS = [mp.mpf(str(w * 5)) for w in _GL_W]            # w*U/2

# ---------------------------------------------------------------------------
# Prime powers n <= 200000 with Lambda(n)/sqrt(n), for the prime sum.
# Terms with log n > max(4, 30 eps) are dropped: there
# exp(-(log n)^2/(4 eps^2)) <= exp(-225) up to the polynomial/log factors,
# so the dropped tail is far below the working precision.
# ---------------------------------------------------------------------------
def _prime_powers(limit=200_000):
    spf = list(range(limit + 1))
    for i in range(2, int(limit ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    out = []
    for n in range(2, limit + 1):
        p = spf[n]
        m = n
        while m % p == 0:
            m //= p
        if m == 1:  # n is a prime power p^k, Lambda(n) = log p
            out.append((mp.log(n), mp.log(p) / mp.sqrt(n)))
    return out

_PRIME_POWERS = _prime_powers()

# ---------------------------------------------------------------------------
# Model functions
# ---------------------------------------------------------------------------
def alpha(eps):
    return 2 * mp.sqrt(mp.pi) * eps

def w_lambda(lam, k):
    return 2 * mp.cos(lam * mp.log(k)) ** 2

def h4(lam):
    """Hecke weight at n=4: (2/9)(1 + 2 cos(2 lambda log 2))^2."""
    return (2 / mp.mpf(9)) * (1 + 2 * mp.cos(2 * lam * LOG2)) ** 2

def K2(lam, eps):
    return w_lambda(lam, 2) * (alpha(eps) * 5 * SQRT2 / 3 - SQRT2 * LOG2)

def K4(lam, eps):
    return w_lambda(lam, 4) * (alpha(eps) * mp.mpf(59) / 15 - LOG2)

def _pole_term(lam, eps):
    return (4 * mp.sqrt(mp.pi) * eps
            * (mp.e ** (eps ** 2 / 4)
               + mp.e ** (eps ** 2 * (mp.mpf(1) / 4 - 4 * lam ** 2))
               * mp.cos(2 * lam * eps ** 2)))

def _arch_term_gl(lam, eps):
    """(1/pi) int ghat(r) Re psi(1/4 + i r/2) dr, via r = u/eps."""
    total = mp.mpf(0)
    shift = 2 * lam * eps
    for u, wt in zip(_GL_NODES, _GL_WEIGHTS):
        f = (mp.e ** (-u * u)
             + mp.mpf("0.5") * mp.e ** (-(u - shift) ** 2)
             + mp.mpf("0.5") * mp.e ** (-(u + shift) ** 2))
        total += wt * f * mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * u / (2 * eps)))
    return 2 * total / mp.sqrt(mp.pi)

def _arch_term_quad(lam, eps):
    """Same integral by mpmath adaptive quadrature (cross-check)."""
    a = alpha(eps)
    def integrand(r):
        ghat = a * (mp.e ** (-(eps * r) ** 2)
                    + mp.mpf("0.5") * mp.e ** (-(eps * (r - 2 * lam)) ** 2)
                    + mp.mpf("0.5") * mp.e ** (-(eps * (r + 2 * lam)) ** 2))
        return ghat * mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * r / 2))
    return mp.quad(integrand, [0, mp.inf]) / mp.pi

def _prime_sum(lam, eps):
    cutoff = max(mp.mpf(4), 30 * eps)
    total = mp.mpf(0)
    for t, coeff in _PRIME_POWERS:
        if t > cutoff:
            break
        total += coeff * mp.e ** (-t * t / (4 * eps * eps)) * 2 * mp.cos(lam * t) ** 2
    return total

def D_lambda(lam, eps, arch=_arch_term_gl):
    return (_pole_term(lam, eps) + arch(lam, eps)
            - 2 * mp.log(mp.pi) - 2 * _prime_sum(lam, eps))

def lambda_min(lam, eps, D=None):
    if D is None:
        D = D_lambda(lam, eps)
    k2, k4 = K2(lam, eps), K4(lam, eps)
    return min(D - k4, D + k4 / 2 - mp.sqrt(k4 * k4 / 4 + 2 * k2 * k2))

# ---------------------------------------------------------------------------
# Root finding: safeguarded secant (Illinois false position) on a bracket
# ---------------------------------------------------------------------------
def find_root(f, a, b, tol=mp.mpf("1e-14"), max_iter=100):
    fa, fb = f(a), f(b)
    assert fa * fb < 0, f"no sign change on [{a}, {b}]: {fa}, {fb}"
    side = 0
    for _ in range(max_iter):
        c = (fb * a - fa * b) / (fb - fa)
        if not (a < c < b):
            c = (a + b) / 2
        fc = f(c)
        if fc == 0 or b - a < tol:
            return c
        if fa * fc < 0:
            b, fb = c, fc
            if side == -1:
                fa /= 2
            side = -1
        else:
            a, fa = c, fc
            if side == 1:
                fb /= 2
            side = 1
    return (a + b) / 2

# ---------------------------------------------------------------------------
# Main computation
# ---------------------------------------------------------------------------
EXPECTED = {
    # lam: (eps_star, eps_eq, lambda_min at eps_eq)
    "0.7": ("0.03145812308", "0.04887849934", "-0.261212689"),
    "1.3": ("0.1236674845", "0.1375444633", "-0.065582349"),
}

def main():
    lo, hi = mp.mpf("0.002"), mp.mpf("0.4")
    for lam_str, (exp_star, exp_eq, exp_lmin) in EXPECTED.items():
        lam = mp.mpf(lam_str)

        eps_star = find_root(lambda e: lambda_min(lam, e), lo, hi)
        eps_eq = find_root(lambda e: D_lambda(lam, e) - h4(lam), lo, hi)
        lmin_eq = lambda_min(lam, eps_eq)

        # Cross-check the diagonal at both roots with adaptive quadrature.
        for e in (eps_star, eps_eq):
            d_gl = D_lambda(lam, e)
            d_quad = D_lambda(lam, e, arch=_arch_term_quad)
            assert abs(d_gl - d_quad) < mp.mpf("1e-9"), (lam, e, d_gl - d_quad)

        print(f"lambda = {lam_str}")
        print(f"  eps* (PSD crossover)   = {mp.nstr(eps_star, 14)}"
              f"   D = {mp.nstr(D_lambda(lam, eps_star), 12)},"
              f" K2 = {mp.nstr(K2(lam, eps_star), 12)},"
              f" K4 = {mp.nstr(K4(lam, eps_star), 12)}")
        print(f"  eps_eq (D = h4)        = {mp.nstr(eps_eq, 14)}"
              f"   h4 = {mp.nstr(h4(lam), 12)},"
              f" lambda_min = {mp.nstr(lmin_eq, 12)}")

        assert abs(eps_star - mp.mpf(exp_star)) < mp.mpf("2e-9")
        assert abs(eps_eq - mp.mpf(exp_eq)) < mp.mpf("2e-9")
        assert abs(lmin_eq - mp.mpf(exp_lmin)) < mp.mpf("2e-8")
        print("  matches filed values within tolerance")

if __name__ == "__main__":
    main()
