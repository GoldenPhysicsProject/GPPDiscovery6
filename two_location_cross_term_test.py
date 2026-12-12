#!/usr/bin/env python3
"""
Codex two-location cross-term check -- NUMERICAL EVIDENCE ONLY.

Question
--------
For a finite set S of primes let

    U_S(tau) = prod_{p in S} (1 - p^(-1-i tau)) / (1 - p^(-1+i tau)),
    D_S(tau) = -2 * sum_{p in S, k>=1} (log p) p^(-k) cos(tau k log p)

(D_S is minus the tau-derivative of arg U_S).  Does a quadratic form built
from U_S / D_S alone contain an *independent* cross term coupling distinct
locations, e.g. a coefficient depending on log n - log m (n != m), or on
theta_p - theta_q for distinct primes p != q, in Codex's relative-phase
fixing sense?

Forms tested concretely
-----------------------
(a) Delay pairing P = int g(tau) D_S(tau) dtau with a Gaussian bump g.
    Analytic seam form (single sum over locations (p,k) only):
        P = -2 sum_{p,k} (log p) p^(-k) ghat(k log p),
        ghat(xi) = int g(tau) cos(tau xi) dtau
                 = sqrt(2 pi) sigma exp(-sigma^2 xi^2 / 2).
    Additivity over disjoint prime sets / per-prime contributions is checked.

(b) Two-location quadratic form
        Q(a,b) = int w(tau) D_S(tau) cos(tau a) cos(tau b) dtau,  w = g.
    Since cos(tau a) cos(tau b) = (1/2)[cos tau(a-b) + cos tau(a+b)],
        Q(a,b) = (1/2)[H(a-b) + H(a+b)],
        H(c)   = int w(tau) D_S(tau) cos(tau c) dtau
               = -2 sum_{p,k} (log p) p^(-k)
                     * (1/2)[ghat(k log p - c) + ghat(k log p + c)].
    So Q *does* see a-b (and a+b), but only through the test functions;
    the coefficient is the single-location seam sum H evaluated at a+-b.
    There is no double sum over (p,k) != (q,l), i.e. no term coupling
    distinct prime locations inside D_S itself.  Per-prime contributions
    to Q are printed and shown to exhaust Q.

    Packet form through multiplication by U_S: for normalised Gaussian
    packets phi_a(tau) ~ exp(-tau^2/(4 sigma_pkt^2) + i a tau),
      * <U_S phi_a, U_S phi_b> = <phi_a, phi_b> exactly (|U_S| = 1), so the
        two-packet Gram determinant is unchanged by U_S;
      * M(a,b) := <phi_a, U_S phi_b> depends only on b-a (convolution /
        difference kernel), and M(a,a) is independent of a: scalar
        multiplication in tau supplies no absolute-location coupling and
        no independent two-location coefficient.

(c) Twist test.  Twist each prime location independently:
        D_{S,theta}(tau)
            = -2 sum_{p,k} (log p) p^(-k) cos(tau k log p + k theta_p).
    Against even weights (g, and w cos(tau a) cos(tau b)) the sine part
    integrates to zero, leaving a separable sum
        P(theta)    = sum_p f_p(theta_p),
        Q(a,b;theta)= sum_p f_p^{(a,b)}(theta_p),
    with each f_p depending on theta_p only through cos(k theta_p).
    Hence d^2/d theta_p d theta_q = 0 for p != q, while first derivatives
    and diagonal second derivatives are generically nonzero.  Verified by
    central finite differences and by exact additivity of finite twists.

Scope note: this does not claim that an artificially constructed functional
could not insert a coupling by hand -- that insertion would itself be the
extra structure.  Nor does it deny that the product U_S, expanded out, has
composite-location Fourier coefficients; the point is that the delay /
log-derivative is a single-location sum, the two-location forms above are
determined by that single-location data (H at a+-b, resp. a difference
kernel), and no independent p != q / theta_p - theta_q cross coefficient
appears.

Deterministic: stdlib only, fixed grids/parameters, no randomness.
All numbers printed; runtime printed at the end (runtime itself varies).
"""

import cmath
import math
import time

START = time.time()

# ---------------------------------------------------------------- parameters
PRIMES = [2, 3, 5, 7, 11, 13, 17, 19]
SIGMA = 1.5            # Gaussian bump / weight width in tau
SIGMA_PKT = 1.2        # packet envelope width in tau
TAU_MIN, TAU_MAX, TAU_STEP = -15.0, 15.0, 0.005
N_TAU = int(round((TAU_MAX - TAU_MIN) / TAU_STEP)) + 1
TAUS = [TAU_MIN + i * TAU_STEP for i in range(N_TAU)]
TRAP = [TAU_STEP] * N_TAU
TRAP[0] *= 0.5
TRAP[-1] *= 0.5
G_VALS = [math.exp(-t * t / (2.0 * SIGMA * SIGMA)) for t in TAUS]

# Deterministic nonzero base twists, one per prime.
BASE_THETA = {2: 0.31, 3: -0.23, 5: 0.47, 7: 0.19,
              11: -0.41, 13: 0.13, 17: 0.29, 19: -0.37}
ZERO_THETA = {p: 0.0 for p in PRIMES}


def k_terms(p, tol=1e-18):
    """Yield (k, p^-k) while p^-k > tol."""
    k = 1
    pk = 1.0 / p
    while pk > tol and k <= 200:
        yield k, pk
        k += 1
        pk /= p


def ghat(xi):
    return math.sqrt(2.0 * math.pi) * SIGMA * math.exp(-0.5 * SIGMA * SIGMA * xi * xi)


# ------------------------------------------------------------- seam formulas
def seam_H(c, theta, primes=PRIMES):
    """H_theta(c) = int g(tau) D_{S,theta}(tau) cos(tau c) dtau, single sum."""
    total = 0.0
    for p in primes:
        lp = math.log(p)
        th = theta[p]
        for k, pk in k_terms(p):
            total += (-2.0 * lp * pk * math.cos(k * th)
                      * 0.5 * (ghat(k * lp - c) + ghat(k * lp + c)))
    return total


def seam_P(theta, primes=PRIMES):
    """P(theta) = int g(tau) D_{S,theta}(tau) dtau = seam_H(0, theta)."""
    return seam_H(0.0, theta, primes)


def seam_Q(a, b, theta, primes=PRIMES):
    """Q(a,b;theta) = (1/2)[H_theta(a-b) + H_theta(a+b)], single sum."""
    return 0.5 * (seam_H(a - b, theta, primes) + seam_H(a + b, theta, primes))


def dP_dtheta(p, theta):
    lp = math.log(p)
    return sum(2.0 * k * lp * pk * math.sin(k * theta[p]) * ghat(k * lp)
               for k, pk in k_terms(p))


def d2P_dtheta2(p, theta):
    lp = math.log(p)
    return sum(2.0 * k * k * lp * pk * math.cos(k * theta[p]) * ghat(k * lp)
               for k, pk in k_terms(p))


def dQ_dtheta(p, a, b, theta):
    lp = math.log(p)
    total = 0.0
    for c in (a - b, a + b):
        for k, pk in k_terms(p):
            total += (2.0 * k * lp * pk * math.sin(k * theta[p])
                      * 0.5 * (ghat(k * lp - c) + ghat(k * lp + c)))
    return 0.5 * total


# ---------------------------------------------------------- numeric integrals
def make_D(theta, primes=PRIMES):
    """D_{S,theta}(tau) on the tau grid."""
    D = [0.0] * N_TAU
    for p in primes:
        lp = math.log(p)
        th = theta[p]
        for k, pk in k_terms(p, tol=1e-16):
            coeff = -2.0 * lp * pk
            freq = k * lp
            phase = k * th
            for i, t in enumerate(TAUS):
                D[i] += coeff * math.cos(freq * t + phase)
    return D


def numeric_P(D):
    return sum(TRAP[i] * G_VALS[i] * D[i] for i in range(N_TAU))


def numeric_Q(a, b, D):
    return sum(TRAP[i] * G_VALS[i] * D[i]
               * math.cos(TAUS[i] * a) * math.cos(TAUS[i] * b)
               for i in range(N_TAU))


def make_U():
    U = []
    for t in TAUS:
        u = 1.0 + 0.0j
        for p in PRIMES:
            lp = math.log(p)
            u *= ((1.0 - cmath.exp(-lp - 1j * t * lp))
                  / (1.0 - cmath.exp(-lp + 1j * t * lp)))
        U.append(u)
    return U


def packet(a):
    pref = (2.0 * math.pi * SIGMA_PKT * SIGMA_PKT) ** -0.25
    return [pref * math.exp(-t * t / (4.0 * SIGMA_PKT * SIGMA_PKT))
            * cmath.exp(1j * a * t) for t in TAUS]


def inner(f, g):
    return sum(TRAP[i] * f[i].conjugate() * g[i] for i in range(N_TAU))


def fmt(x):
    return f"{x:.12g}"


def main():
    print("Codex two-location cross-term check")
    print("NUMERICAL EVIDENCE ONLY (with the analytic decompositions stated)")
    print(f"primes S = {PRIMES}")
    print(f"sigma (bump/weight) = {SIGMA}, sigma_pkt = {SIGMA_PKT}")
    print(f"tau grid: [{TAU_MIN}, {TAU_MAX}] step {TAU_STEP}, {N_TAU} points, trapezoid")
    print(f"base twists theta = {BASE_THETA}")
    print()

    D0 = make_D(ZERO_THETA)

    # ------------------------------------------------------------------ (a)
    print("(a) Delay pairing is linear/diagonal (single-location seam sum)")
    p_num = numeric_P(D0)
    p_seam = seam_P(ZERO_THETA)
    print(f"  P_numeric  = int g D_S dtau        = {fmt(p_num)}")
    print(f"  P_seam     = -2 sum_(p,k) (log p) p^-k ghat(k log p) = {fmt(p_seam)}")
    print(f"  residual |P_numeric - P_seam|      = {abs(p_num - p_seam):.3e}")

    s1, s2 = PRIMES[:4], PRIMES[4:]
    p_s1, p_s2 = seam_P(ZERO_THETA, s1), seam_P(ZERO_THETA, s2)
    print(f"  P(S1={s1}) = {fmt(p_s1)}")
    print(f"  P(S2={s2}) = {fmt(p_s2)}")
    print(f"  additivity residual |P(S) - P(S1) - P(S2)| = {abs(p_seam - p_s1 - p_s2):.3e}")

    per_prime_P = {p: seam_P(ZERO_THETA, [p]) for p in PRIMES}
    for p in PRIMES:
        print(f"    per-prime P contribution p={p:2d}: {fmt(per_prime_P[p])}")
    print(f"  sum of per-prime contributions     = {fmt(sum(per_prime_P.values()))}")
    print(f"  residual |sum_p P_p - P(S)|        = "
          f"{abs(sum(per_prime_P.values()) - p_seam):.3e}")
    print("  -> pairing is a sum over single locations (p,k); no (p,k)-(q,l) term.")
    print()

    # ------------------------------------------------------------------ (b)
    print("(b) Two-location quadratic form Q(a,b) = int w D_S cos(tau a) cos(tau b) dtau")
    print("    Q(a,b) = (1/2)[H(a-b) + H(a+b)], H = single-location seam sum.")
    pairs = [(math.log(2), math.log(3)), (math.log(2), math.log(5)),
             (math.log(3), math.log(5)), (0.7, 1.3), (1.3, 0.7),
             (math.log(2), math.log(2))]
    for a, b in pairs:
        q_num = numeric_Q(a, b, D0)
        q_seam = seam_Q(a, b, ZERO_THETA)
        h_diff, h_sum = seam_H(a - b, ZERO_THETA), seam_H(a + b, ZERO_THETA)
        print(f"  a={fmt(a)} b={fmt(b)}: Q_numeric={fmt(q_num)} "
              f"Q_seam={fmt(q_seam)} residual={abs(q_num - q_seam):.3e} "
              f"[H(a-b)={fmt(h_diff)}, H(a+b)={fmt(h_sum)}]")

    print("  Dependence on separation at fixed a+b = 2.0 (test functions see a-b):")
    for d in (0.0, 0.5, 1.0, 1.5):
        a, b = (2.0 + d) / 2.0, (2.0 - d) / 2.0
        print(f"    a-b={fmt(d)} a={fmt(a)} b={fmt(b)} Q={fmt(seam_Q(a, b, ZERO_THETA))}")
    print("  Dependence on a+b at fixed a-b = log(3/2):")
    d0 = math.log(3.0 / 2.0)
    for s in (0.5, 1.0, math.log(6), 2.5):
        a, b = (s + d0) / 2.0, (s - d0) / 2.0
        print(f"    a+b={fmt(s)} a={fmt(a)} b={fmt(b)} Q={fmt(seam_Q(a, b, ZERO_THETA))}")

    a, b = math.log(2), math.log(3)
    per_prime_Q = {p: seam_Q(a, b, ZERO_THETA, [p]) for p in PRIMES}
    print(f"  Per-prime contributions to Q(log2, log3) = {fmt(seam_Q(a, b, ZERO_THETA))}:")
    for p in PRIMES:
        print(f"    p={p:2d}: {fmt(per_prime_Q[p])}")
    print(f"  sum of per-prime Q contributions   = {fmt(sum(per_prime_Q.values()))}")
    print(f"  residual |sum_p Q_p - Q|           = "
          f"{abs(sum(per_prime_Q.values()) - seam_Q(a, b, ZERO_THETA)):.3e}")
    print("  -> Q sees a-b only via cos(tau a)cos(tau b); its coefficient is the")
    print("     single-location seam sum H at a+-b. No p!=q / log n - log m cross")
    print("     coefficient inside D_S itself.")
    print()

    # Packet Gram / multiplication-by-U form.
    print("  Packet form through multiplication by U_S:")
    U = make_U()
    max_dev = max(abs(abs(u) - 1.0) for u in U)
    print(f"    max_tau | |U_S(tau)| - 1 | = {max_dev:.3e}")
    pa, pb = packet(a), packet(b)
    Upa = [U[i] * pa[i] for i in range(N_TAU)]
    Upb = [U[i] * pb[i] for i in range(N_TAU)]
    g_aa, g_ab, g_bb = inner(pa, pa), inner(pa, pb), inner(pb, pb)
    gu_aa, gu_ab, gu_bb = inner(Upa, Upa), inner(Upa, Upb), inner(Upb, Upb)
    det_g = g_aa * g_bb - abs(g_ab) ** 2
    det_gu = gu_aa * gu_bb - abs(gu_ab) ** 2
    overlap_exact = math.exp(-0.5 * SIGMA_PKT ** 2 * (a - b) ** 2)
    print(f"    a=log2={fmt(a)}, b=log3={fmt(b)}")
    print(f"    Gram(phi_a,phi_b)      = [[{fmt(g_aa.real)}, {fmt(g_ab.real)}], "
          f"[{fmt(g_ab.real)}, {fmt(g_bb.real)}]] (imag parts "
          f"{g_ab.imag:.3e})")
    print(f"    overlap exact exp(-sigma_pkt^2 (a-b)^2/2) = {fmt(overlap_exact)}")
    print(f"    Gram(U phi_a,U phi_b)  off-diagonal = {fmt(gu_ab.real)} "
          f"+ {fmt(gu_ab.imag)}i")
    print(f"    |<U phi_a,U phi_b> - <phi_a,phi_b>| = {abs(gu_ab - g_ab):.3e}")
    print(f"    det Gram               = {fmt(det_g.real)}")
    print(f"    det Gram through U_S   = {fmt(det_gu.real)}")
    print(f"    |det difference|       = {abs(det_gu - det_g):.3e}")

    def M(x, y):
        return inner(packet(x), [U[i] * v for i, v in enumerate(packet(y))])

    m_ab = M(a, b)
    m_shift = M(a + 0.7, b + 0.7)
    print(f"    M(a,b)=<phi_a,U_S phi_b>           = {fmt(m_ab.real)} + {fmt(m_ab.imag)}i")
    print(f"    M(a+0.7,b+0.7) (same b-a)          = {fmt(m_shift.real)} + {fmt(m_shift.imag)}i")
    print(f"    shift-invariance residual |M(a+0.7,b+0.7)-M(a,b)| = {abs(m_shift - m_ab):.3e}")
    for x in (0.0, math.log(2), math.log(3), 1.7):
        m_xx = M(x, x)
        print(f"    M({fmt(x)},{fmt(x)}) diagonal = {fmt(m_xx.real)} + {fmt(m_xx.imag)}i")
    for sep in (0.0, math.log(3.0 / 2.0), math.log(5.0 / 2.0), 1.0):
        m_sep = M(0.0, sep)
        print(f"    M(0,{fmt(sep)}) separation-only value = {fmt(m_sep.real)} + {fmt(m_sep.imag)}i")
    print("  -> multiplication by U_S is unitary on packets (Gram/det unchanged)")
    print("     and its packet kernel is difference-only, M(a,b)=M(0,b-a): no")
    print("     absolute-location or independent two-location coupling.")
    print()

    # ------------------------------------------------------------------ (c)
    print("(c) Independent per-prime twist test")
    D_theta = make_D(BASE_THETA)
    p_theta_num = numeric_P(D_theta)
    p_theta = seam_P(BASE_THETA)
    q_theta_num = numeric_Q(a, b, D_theta)
    q_theta = seam_Q(a, b, BASE_THETA)
    print(f"  P(theta)_numeric = {fmt(p_theta_num)}, P(theta)_seam = {fmt(p_theta)}, "
          f"residual = {abs(p_theta_num - p_theta):.3e}")
    print(f"  Q(log2,log3;theta)_numeric = {fmt(q_theta_num)}, "
          f"Q_seam = {fmt(q_theta)}, residual = {abs(q_theta_num - q_theta):.3e}")

    h = 0.01
    print(f"  Central finite differences, h = {h}, at base theta:")
    for p in (2, 3, 5):
        tp = dict(BASE_THETA); tp[p] += h
        tm = dict(BASE_THETA); tm[p] -= h
        fd_p = (seam_P(tp) - seam_P(tm)) / (2.0 * h)
        fd_q = (seam_Q(a, b, tp) - seam_Q(a, b, tm)) / (2.0 * h)
        print(f"    dP/dtheta_{p}: FD={fmt(fd_p)} analytic={fmt(dP_dtheta(p, BASE_THETA))} "
              f"residual={abs(fd_p - dP_dtheta(p, BASE_THETA)):.3e}")
        print(f"    dQ/dtheta_{p}: FD={fmt(fd_q)} analytic={fmt(dQ_dtheta(p, a, b, BASE_THETA))} "
              f"residual={abs(fd_q - dQ_dtheta(p, a, b, BASE_THETA)):.3e}")

    for p in (2, 3, 5):
        tp = dict(BASE_THETA); tp[p] += h
        tm = dict(BASE_THETA); tm[p] -= h
        fd2 = (seam_P(tp) - 2.0 * seam_P(BASE_THETA) + seam_P(tm)) / (h * h)
        print(f"    d2P/dtheta_{p}^2 (diagonal): FD={fmt(fd2)} "
              f"analytic={fmt(d2P_dtheta2(p, BASE_THETA))} "
              f"residual={abs(fd2 - d2P_dtheta2(p, BASE_THETA)):.3e}")

    print("  Mixed second derivatives (p != q), expect 0:")
    for p, q in ((2, 3), (2, 5), (3, 7), (5, 11)):
        def shifted(dp, dq, p=p, q=q):
            t = dict(BASE_THETA)
            t[p] += dp
            t[q] += dq
            return t
        mixed_p = (seam_P(shifted(h, h)) - seam_P(shifted(h, -h))
                   - seam_P(shifted(-h, h)) + seam_P(shifted(-h, -h))) / (4.0 * h * h)
        mixed_q = (seam_Q(a, b, shifted(h, h)) - seam_Q(a, b, shifted(h, -h))
                   - seam_Q(a, b, shifted(-h, h)) + seam_Q(a, b, shifted(-h, -h))) / (4.0 * h * h)
        print(f"    d2P/dtheta_{p} dtheta_{q} = {mixed_p:.3e}   "
              f"d2Q/dtheta_{p} dtheta_{q} = {mixed_q:.3e}")

    print("  Exact additivity of finite twists (no theta_p - theta_q term):")
    for p, q in ((2, 3), (3, 7)):
        t_both = dict(ZERO_THETA); t_both[p] = BASE_THETA[p]; t_both[q] = BASE_THETA[q]
        t_p = dict(ZERO_THETA); t_p[p] = BASE_THETA[p]
        t_q = dict(ZERO_THETA); t_q[q] = BASE_THETA[q]
        lhs = seam_P(t_both) - seam_P(ZERO_THETA)
        rhs = (seam_P(t_p) - seam_P(ZERO_THETA)) + (seam_P(t_q) - seam_P(ZERO_THETA))
        lhs_q = seam_Q(a, b, t_both) - seam_Q(a, b, ZERO_THETA)
        rhs_q = ((seam_Q(a, b, t_p) - seam_Q(a, b, ZERO_THETA))
                 + (seam_Q(a, b, t_q) - seam_Q(a, b, ZERO_THETA)))
        print(f"    p={p}, q={q}: P twist change both={fmt(lhs)} sum of singles={fmt(rhs)} "
              f"residual={abs(lhs - rhs):.3e}")
        print(f"    p={p}, q={q}: Q twist change both={fmt(lhs_q)} sum of singles={fmt(rhs_q)} "
              f"residual={abs(lhs_q - rhs_q):.3e}")
    print("  -> twists enter only via cos(k theta_p) per location; the twist")
    print("     Hessian of P and Q is diagonal. First/diagonal derivatives are")
    print("     nonzero, mixed derivatives are zero (to rounding).")
    print()

    # ------------------------------------------------------------ conclusion
    print("CONCLUSION -- NUMERICAL EVIDENCE ONLY")
    print("  Relative-phase fixing is NOT supplied by U_S / D_S alone in the")
    print("  forms tested: (a) the delay pairing is a single-location seam sum;")
    print("  (b) Q(a,b) sees a-b only through the test functions, with coefficient")
    print("  (1/2)[H(a-b)+H(a+b)] from that same single-location sum, and the")
    print("  packet Gram through multiplication by U_S is unchanged with a")
    print("  difference-only kernel M(a,b)=M(0,b-a); (c) per-prime twists act")
    print("  diagonally, d2/d theta_p d theta_q = 0 for p != q. No independent")
    print("  cross coefficient depending on log n - log m (n != m) or")
    print("  theta_p - theta_q (p != q) appears.")
    print("  What would add relative-phase fixing: an operator that mixes")
    print("  locations -- e.g. an intertwiner with a genuinely off-diagonal")
    print("  kernel K(u,v) (not a function of u-v alone and not scalar")
    print("  multiplication in tau), a principal-series map between packet")
    print("  spaces, or a scattering operator acting on packet space whose")
    print("  matrix elements couple distinct locations. That operator is")
    print("  additional structure beyond U_S alone.")
    print()
    print(f"runtime_seconds = {time.time() - START:.3f}")


if __name__ == "__main__":
    main()
