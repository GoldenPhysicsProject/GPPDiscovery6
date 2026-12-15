#!/usr/bin/env python3
"""
kappa_N extension: pole-killed cosine window basis at L = 0.8, 0.9, 1.0
in high precision (mpmath), testing whether the plateau collapse seen at
L = 0.4..0.7 (float64, kappa_N.py) continues.

Same definitions as kappa_N.py / README.md:
  g_j(x) = cos(a_j x) on [-L, L], a_j = (j+1/2) pi / L, L2 Gram = L*I,
  pole-killed: hat g(i/2) = int g cosh(x/2) = 0,
  kappa_N(L) = min Q(g)/||g||^2 over pole-killed span,
  Q = pole + archimedean - primes (Guinand-Weil, arithmetic side only).

Why a new assembly: float64 hits its floor around kappa ~ 1e-10.
Here everything is mpmath at DPS digits.

Archimedean term, rewritten in the u (autocorrelation) domain.
With F_jk(u) = int g_j(x) g_k(x-u) dx (even in u, support |u| <= 2L),
the archimedean part of Q is
  A_jk = (1/pi) int_0^inf hat_j(t) hat_k(t) Psi(t) dt,
  Psi(t) = Re psi(1/4 + it/2) - log pi.
Using psi(z) = -gamma + sum_{n>=0} [1/(n+1) - 1/(n+z)] and
(1/2pi) int e^{-itu} (n+1/4)/((n+1/4)^2 + t^2/4) dt = exp(-(2n+1/2)|u|),
summing the geometric series sum_n exp(-(2n+1/2)u) = K(u) := e^{u/2}/(2 sinh u)
(u > 0) and pairing the harmonic divergence against the 1/(2u) singularity
of K at u = 0 gives, with f0 = F_jk(0) = L delta_jk,
  A_jk = f0*(-gamma - log pi - log 2)
         + 2 int_0^1   [f0/(2u) - F_jk(u) K(u)] du
         - 2 int_1^{2L} F_jk(u) K(u) du        (second integral if 2L > 1)
The bracket is regular at u = 0.  This identity is validated below against
the float64 t-domain assembly of kappa_N.py at L = 0.5, 0.6, 0.7
(plateau values from README) before any L >= 0.8 number is quoted.

Quadrature: composite Gauss-Legendre (nodes/weights computed in mpmath by
Newton on Legendre polynomials), panel width <= PANEL, GL order GLN.
F_jk(u) in closed form (u >= 0):
  j != k: (-1)^{j+k} [a_k sin(a_j u) - a_j sin(a_k u)] / (a_k^2 - a_j^2)
  j == k: (L - u/2) cos(a_j u) + sin(a_j u)/(2 a_j)
Prime term finite: n <= e^{2L}; pole term 2 hp_j hp_k with
hp_j = hat_j(i/2) = 2 a_j (-1)^j cosh(L/2)/(a_j^2 + 1/4).
Pole-killed basis: Householder reflection sending hp/||hp|| to e_0;
Z = H[:, 1:] is orthonormal and hp^T Z = 0.  kappa by mpmath inverse iteration on
Z^T Q Z / L.  Q assembled once at NMAX; smaller N are principal submatrices
(basis is nested).

Numerical evidence only. No claim about RH. Nothing filed.
"""
import os, sys
import numpy as np
import mpmath as mp

DPS = 70
mp.mp.dps = DPS
NMAX = int(os.environ.get("KAPPA_NMAX", "40"))
PANEL = mp.mpf("0.02")
GLN = 20

# ---------- Gauss-Legendre nodes/weights in high precision ----------
def legendre_p_dp(n, x):
    """P_n(x), P_n'(x) by recurrence."""
    p0, p1 = mp.mpf(1), x
    if n == 0:
        return p0, mp.mpf(0)
    for k in range(2, n + 1):
        p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
    dp = n * (x * p1 - p0) / (x * x - 1)
    return p1, dp

def gauss_legendre(n):
    xs, ws = [], []
    for i in range(1, n // 2 + 1):
        x = mp.cos(mp.pi * (i - mp.mpf("0.25")) / (n + mp.mpf("0.5")))
        for _ in range(100):
            p, dp = legendre_p_dp(n, x)
            dx = p / dp
            x -= dx
            if abs(dx) < mp.mpf(10) ** (-(DPS - 5)):
                break
        _, dp = legendre_p_dp(n, x)
        w = 2 / ((1 - x * x) * dp * dp)
        xs += [-x, x]
        ws += [w, w]
    if n % 2 == 1:
        _, dp = legendre_p_dp(n, mp.mpf(0))
        xs.append(mp.mpf(0)); ws.append(2 / (dp * dp))
    order = np.argsort([float(x) for x in xs])
    return [xs[i] for i in order], [ws[i] for i in order]

GLX, GLW = gauss_legendre(GLN)

# ---------- series for D(u) = 1/(2u) - K(u), K = e^{u/2}/(2 sinh u) ----------
def _series_D(order=40):
    """Coefficients of D(u) = sum_{m>=0} d_m u^m, via formal power series:
    K(u) = (1/(2u)) * e^{u/2} * u/sinh(u)."""
    # s(u) = sinh(u)/u = sum u^{2m}/(2m+1)!
    s = [mp.mpf(0)] * (order + 1)
    for m in range(order // 2 + 1):
        s[2 * m] = 1 / mp.factorial(2 * m + 1)
    # invert s -> inv, inv[0]=1
    inv = [mp.mpf(0)] * (order + 1)
    inv[0] = 1
    for m in range(1, order + 1):
        inv[m] = -sum(s[k] * inv[m - k] for k in range(1, m + 1))
    # h = e^{u/2} * inv
    e = [(mp.mpf(1) / 2) ** m / mp.factorial(m) for m in range(order + 1)]
    h = [sum(e[k] * inv[m - k] for k in range(m + 1)) for m in range(order + 1)]
    # D = (1 - h(u)) / (2u); h(0)=1
    return [-h[m + 1] / 2 for m in range(order)]

D_COEF = _series_D()

def D_of_u(u):
    if u < mp.mpf("0.25"):
        acc = mp.mpf(0)
        for c in reversed(D_COEF):
            acc = acc * u + c
        return acc
    return 1 / (2 * u) - mp.e ** (u / 2) / (2 * mp.sinh(u))

def K_of_u(u):
    return mp.e ** (u / 2) / (2 * mp.sinh(u))

# ---------- F_jk(u) matrix ----------
def F_matrix(a, sgn, L, u):
    """F_jk(u) for u >= 0 as numpy object array of mp.mpf."""
    N = len(a)
    sinau = np.array([mp.sin(ai * u) for ai in a], dtype=object)
    a_col = np.array(a, dtype=object)[:, None]
    a_row = np.array(a, dtype=object)[None, :]
    s_col = sinau[:, None]
    s_row = sinau[None, :]
    # off-diagonal formula; diagonal overwritten below
    num = a_row * s_col - a_col * s_row
    den = a_row ** 2 - a_col ** 2
    for j in range(N):
        den[j, j] = mp.mpf(1)  # placeholder, diagonal overwritten below
    sgn_arr = np.array(sgn, dtype=object)
    F = (sgn_arr[:, None] * sgn_arr[None, :]) * num / den
    for j in range(N):
        F[j, j] = (L - u / 2) * mp.cos(a[j] * u) + sinau[j] / (2 * a[j])
    return F

def lam_table(nmax):
    sieve = [True] * (nmax + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(nmax ** 0.5) + 1):
        if sieve[i]:
            for m in range(i * i, nmax + 1, i):
                sieve[m] = False
    lam = {}
    for p in range(2, nmax + 1):
        if sieve[p]:
            pk = p
            while pk <= nmax:
                lam[pk] = mp.log(p)
                if pk > nmax // p:
                    break
                pk *= p
    return lam

# ---------- assemble Q at NMAX ----------
def assemble_Q(L, panel=PANEL):
    """Separable assembly. Off-diagonal archimedean entries come from the
    1-D sine transform I_j = int_0^{2L} -2K(u) sin(a_j u) du via
      A_jk = (-1)^{j+k} [a_k I_j - a_j I_k] / (a_k^2 - a_j^2),  j != k,
    diagonal entries from per-mode integrals of
      2[L D(u) + (L - F_jj(u)) K(u)] (u<1),  -2 F_jj(u) K(u) (u>1).
    This avoids a 40x40 mpmath matrix at every quadrature node."""
    L = mp.mpf(L)
    N = NMAX
    a = [(j + mp.mpf("0.5")) * mp.pi / L for j in range(N)]
    sgn = [(-1) ** j for j in range(N)]
    edges = [mp.mpf(0)]
    x = mp.mpf(0)
    while x < 2 * L:
        x = min(x + panel, 2 * L)
        edges.append(x)
    if 2 * L > 1 and all(abs(e - 1) > mp.mpf("1e-30") for e in edges):
        edges = sorted(edges + [mp.mpf(1)])
    Ivec = np.array([mp.mpf(0)] * N, dtype=object)
    diag = np.array([mp.mpf(0)] * N, dtype=object)
    a_arr = np.array(a, dtype=object)
    for lo, hi in zip(edges[:-1], edges[1:]):
        mid, half = (lo + hi) / 2, (hi - lo) / 2
        for gx, gw in zip(GLX, GLW):
            u = mid + half * gx
            w = half * gw
            K = K_of_u(u)
            sinau = np.array([mp.sin(ai * u) for ai in a], dtype=object)
            cosau = np.array([mp.cos(ai * u) for ai in a], dtype=object)
            Ivec = Ivec + (-2 * K * w) * sinau
            Fdiag = (L - u / 2) * cosau + sinau / (2 * a_arr)
            if u < 1:
                diag = diag + w * (2 * L * D_of_u(u) + 2 * (L - Fdiag) * K)
            else:
                diag = diag + w * (-2 * Fdiag * K)
    A = np.zeros((N, N), dtype=object)
    for i in range(N):
        for j in range(N):
            if i == j:
                A[i, j] = diag[i] + L * (-mp.euler - mp.log(mp.pi) - mp.log(2))
            else:
                A[i, j] = (sgn[i] * sgn[j]
                           * (a[j] * Ivec[i] - a[i] * Ivec[j])
                           / (a[j] ** 2 - a[i] ** 2))
    Q = A
    # pole term
    hp = [2 * a[j] * sgn[j] * mp.cosh(L / 2) / (a[j] ** 2 + mp.mpf("0.25"))
          for j in range(N)]
    for i in range(N):
        for j in range(N):
            Q[i, j] += 2 * hp[i] * hp[j]
    # prime term: -2 sum Lambda(n)/sqrt(n) F_jk(log n), n <= e^{2L}
    nmax = int(mp.e ** (2 * L)) + 1
    for n, lam in lam_table(nmax).items():
        u = mp.log(n)
        if u >= 2 * L:
            continue
        F = F_matrix(a, sgn, L, u)
        coef = -2 * lam / mp.sqrt(n)
        Q = Q + F * coef
    # symmetrize exactly
    for i in range(N):
        for j in range(i + 1, N):
            v = (Q[i, j] + Q[j, i]) / 2
            Q[i, j] = Q[j, i] = v
    return Q, hp, a

def kappa_and_mode(Q, hp, L, N):
    """Smallest eigenvalue of Z^T Q_N Z / L, Z orthonormal pole-killed basis;
    also return eigenvector in original cosine coefficients (L2-normalized g)."""
    L = mp.mpf(L)
    h = mp.matrix(hp[:N])
    hn = mp.sqrt(sum(x * x for x in h))
    v = h / hn
    w = v.copy()
    w[0] += 1
    wn2 = sum(x * x for x in w)
    # Householder H = I - 2 w w^T/(w^T w); Z = H[:,1:]
    Z = mp.matrix(N, N - 1)
    for i in range(N):
        for j in range(1, N):
            Z[i, j - 1] = (1 if i == j else 0) - 2 * w[i] * w[j] / wn2
    Qm = mp.matrix(N, N)
    for i in range(N):
        for j in range(N):
            Qm[i, j] = Q[i, j]
    B = (Z.T * Qm * Z) / L
    # exact symmetrize
    for i in range(N - 1):
        for j in range(i + 1, N - 1):
            vv = (B[i, j] + B[j, i]) / 2
            B[i, j] = B[j, i] = vv
    # Smallest eigenpair by inverse iteration in mpmath, seeded by the
    # float64 eigenvector (mp.eigsy at dps=70 is prohibitively slow).
    # Certificate: residual ||B y - kappa y||_2 bounds the eigenvalue error
    # for symmetric B; printed by caller via global LAST_RESIDUAL.
    Bf = np.array([[float(B[i, j]) for j in range(N - 1)] for i in range(N - 1)])
    evals_f, evecs_f = np.linalg.eigh(Bf)
    y = mp.matrix([mp.mpf(str(evecs_f[i, 0])) for i in range(N - 1)])
    y = y / mp.sqrt(sum(t * t for t in y))
    kappa = None
    for _ in range(14):
        By = B * y
        kappa = sum(y[i] * By[i] for i in range(N - 1))
        # shift by kappa (tiny) to keep the solve nonsingular
        Bs = B.copy()
        for i in range(N - 1):
            Bs[i, i] += kappa if kappa > 0 else mp.mpf("1e-60")
        z = mp.lu_solve(Bs, y)
        zn = mp.sqrt(sum(t * t for t in z))
        y_new = z / zn
        if sum(y[i] * y_new[i] for i in range(N - 1)) < 0:
            y_new = -y_new
        delta = mp.sqrt(sum((y_new[i] - y[i]) ** 2 for i in range(N - 1)))
        y = y_new
        if delta < mp.mpf(10) ** (-(DPS - 30)):
            break
    By = B * y
    kappa = sum(y[i] * By[i] for i in range(N - 1))
    resid = mp.sqrt(sum((By[i] - kappa * y[i]) ** 2 for i in range(N - 1)))
    global LAST_RESIDUAL, LAST_GAP_FLOAT
    LAST_RESIDUAL = resid
    LAST_GAP_FLOAT = float(evals_f[1] - evals_f[0]) if N > 2 else float("nan")
    E = [kappa]
    idx = 0
    c = Z * y  # cosine coefficients; ||g||^2 = L * sum c_j^2
    scale = 1 / mp.sqrt(L * sum(x * x for x in c))
    c = c * scale
    if c[max(range(N), key=lambda i: abs(c[i]))] < 0:
        c = -c
    return E[idx], c, Z

def fmt(x, digits=6):
    return mp.nstr(x, digits, strip_zeros=False)

def mode_report(L, Q, hp, a, N=NMAX):
    """Near-null mode shape at given N. Coefficients from mpmath;
    shape diagnostics in float64 (identification only, not kappa)."""
    k, c, Z = kappa_and_mode(Q, hp, L, N)
    cf = np.array([float(x) for x in c])
    af = np.array([float(x) for x in a[:N]])
    Lf = float(L)
    print(f"\nnear-null mode L={fmt(L,3)} N={N} kappa={fmt(k,8)}")
    print("  pole-kill residual |hp^T c| =",
          fmt(abs(sum(hp[j] * c[j] for j in range(N))), 3))
    print("  coefficients c_j (g = sum c_j cos(a_j x), ||g||_2 = 1):")
    for j0 in range(0, N, 8):
        print("   ", " ".join(f"c{j}={cf[j]:+.5f}" for j in range(j0, min(j0 + 8, N))))
    energy = Lf * cf ** 2  # fraction of ||g||^2 per mode (sums to 1)
    print(f"  energy fraction j<4: {energy[:4].sum():.4f}  j<8: {energy[:8].sum():.4f}"
          f"  j<16: {energy[:16].sum():.4f}  j>=24: {energy[24:].sum():.2e}")
    print(f"  participation ratio (sum e)^2/sum e^2 = {1.0/np.sum(energy**2):.2f} modes")
    xs = np.linspace(0, Lf, 20001)
    g = np.cos(np.outer(xs, af)) @ cf
    print("  g(x) at x/L = 0,0.1,...,1.0:")
    print("   ", " ".join(f"{g[int(round(q*20000))]:+.4f}" for q in np.linspace(0, 1, 11)))
    outer = np.trapz(g[xs > Lf/2] ** 2, xs[xs > Lf/2]) * 2
    print(f"  L2 mass fraction in outer half |x|>L/2: {outer:.4f}")
    # hat g(t) = sum c_j [sin((a_j+t)L)/(a_j+t) + sin((a_j-t)L)/(a_j-t)]
    ts = np.linspace(0, 80, 32001)
    hat = np.zeros_like(ts)
    for j in range(N):
        with np.errstate(divide="ignore", invalid="ignore"):
            term = (np.sin((af[j] + ts) * Lf) / (af[j] + ts)
                    + np.sin((af[j] - ts) * Lf) / (af[j] - ts))
        term = np.where(np.abs(af[j] - ts) < 1e-12, Lf + np.sin(2 * af[j] * Lf) / (2 * af[j]), term)
        hat += cf[j] * term
    gamma1 = 14.134725141734693
    mass_below = np.trapz(hat[ts <= gamma1] ** 2, ts[ts <= gamma1]) / np.pi
    mass_total = np.trapz(hat ** 2, ts) / np.pi
    tpeak = ts[np.argmax(np.abs(hat))]
    print(f"  hat g: peak |hat g| at t={tpeak:.2f}, |hat g(peak)|={np.max(np.abs(hat)):.4f},"
          f" hat g(0)={hat[0]:+.4f}")
    print(f"  spectral mass fraction below gamma1=14.1347: {mass_below:.4f}"
          f" (total to t=80: {mass_total:.4f}, Parseval=1)")
    for t0 in [0, 2, 4, 6, 8, 10, 12, 14.1347, 18, 24, 32]:
        i = int(round(t0 / 80 * 32000))
        print(f"    |hat g({t0:7.4f})| = {abs(hat[i]):.5f}")
    return k, c

if __name__ == "__main__":
    Ls = [mp.mpf(s) for s in sys.argv[1:]] or \
        [mp.mpf(s) for s in ("0.5", "0.6", "0.7", "0.8", "0.9", "1.0")]
    Ns = [n for n in [4, 8, 16, 24, 32, 40, 48, 56, 64] if n <= NMAX]
    print(f"mpmath dps={DPS}, NMAX={NMAX}, GL order={GLN}, panel<={PANEL}")
    print("pole-killed cosine basis, kappa_N(L) = min Q(g)/||g||^2")
    print("validation targets (float64, README): L=0.5 kappa32=1.31e-2,"
          " L=0.6 kappa32=7.65e-5, L=0.7 kappa32=6.39e-8")
    results = {}
    for L in Ls:
        Q, hp, a = assemble_Q(L)
        row = {}
        for N in Ns:
            k, c, Z = kappa_and_mode(Q, hp, L, N)
            row[N] = k
            print(f"L={fmt(L,3)} N={N:3d} kappa={fmt(k,8)}"
                  f"  resid={fmt(LAST_RESIDUAL,2)} gap_f64={LAST_GAP_FLOAT:.3e}")
            sys.stdout.flush()
        results[L] = (row, Q, hp, a)
    print("\nplateau summary:")
    prev = None
    for L in Ls:
        k32, k40 = results[L][0][32], results[L][0][Ns[-1]]
        ratio = f"  kappa_max ratio to prev L: {fmt(k40/prev,4)}" if prev else ""
        print(f"L={fmt(L,3)} kappa_32={fmt(k32,8)} kappa_{Ns[-1]}={fmt(k40,8)}"
              f" kappa_max/kappa32={fmt(k40/k32,4)}{ratio}")
        prev = k40
    # near-null mode shapes for the new L values (and L=0.7 for contrast)
    for L in Ls:
        if L >= mp.mpf("0.7"):
            row, Q, hp, a = results[L]
            mode_report(L, Q, hp, a, N=NMAX)
    # quadrature check: panel halving at the stiffest L
    L = Ls[-1]
    Q2, hp2, a2 = assemble_Q(L, panel=PANEL / 2)
    k2, _, _ = kappa_and_mode(Q2, hp2, L, 32)
    k1 = results[L][0][32]
    print(f"\nquadrature check L={fmt(L,3)} N=32: panel {PANEL} kappa={fmt(k1,10)}"
          f"  panel {PANEL/2} kappa={fmt(k2,10)}"
          f"  rel diff={fmt(abs(k2-k1)/k1,3)}")
