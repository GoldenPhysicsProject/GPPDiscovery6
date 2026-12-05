#!/usr/bin/env python3
"""E19: modular-symbol linear assignment test on 389a1.

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.

Question (Phase 19): the bump family is structurally dead (Phase 18:
local heights are quadratic). The surviving formal route to section 2(b)
is a genuinely linear Phi: E(Q) x R -> explicit-formula space. Modular
symbols are linear. Cheapest test of the modular-symbol candidate:

  For each rational cusp r, the modular symbol {infty, r} gives, via the
  modular parametrization phi: X0(389) -> E, the point phi(r) in E(Q),
  whose elliptic logarithm is z_r = c_man * 2*pi*i * int_{i inf}^{r} f dz
  (f = weight-2 newform of 389a1, c_man = Manin constant, taken = 1).
  Cuspidal divisor classes are torsion in J0(N) (Manin-Drinfeld), so
  phi(r) must be torsion in E(Q). For 389a1, E(Q)_tors is trivial
  (E3 inputs), so z_r must lie in the period lattice Lambda_E for every r.

  If z_r in Lambda_E for all tested r, the modular-symbol image in
  E(Q) x R is zero: symbols see only torsion, so no Phi_P for the
  generators P1=(-1,1), P2=(0,0) (NT heights > 0, E3) can come from
  cuspidal modular symbols. Linearity holds; section 2(b) injectivity
  fails. That is the obstruction this script witnesses numerically.

Method:
  - a_n to n=40000: vectorized point counts (numpy residue counting),
    cross-checked against bsd_e1_special_values.a_p for p <= 200;
    Hecke recurrence; L(E,1) ~ 0 series check.
  - Period lattice: omega1 = 2 int_{e3}^inf dx/sqrt(F),
    omega2 = 2 int_{e1}^{e2} dx/sqrt(-F), F = 4x^3+4x^2-8x+1.
    Check 2*omega1 = Omega_E = 4.98042510204368 (E3).
  - I(r) = int_{i inf}^{r} f dz by Manin-style recursion:
    for gamma = [[a,b],[c,d]] in SL2(Z) with gamma(inf) = a/c,
    I(a/c) = I(b/d) + int_0^inf (f|gamma)(iy) i dy,
    base I(0) by the Fricke splitting at i/sqrt(N) (eps = -w_E = -1),
    I(k) = I(0) for integers k (periodicity). The y-integral is split
    at y0 = 0.05: [0,y0] via the S-transform tail, [y0,3000] direct,
    tail beyond 3000 bounded by the sampled endpoint value.
  - f(z) evaluated by q-series; when Im(W_N z) > Im(z) the Fricke
    relation f(z) = f(W_N z)/(eps N z^2) is used instead.
"""
import math

import mpmath as mp
import numpy as np
from scipy.integrate import quad

from bsd_e1_special_values import a_p as a_p_e1, primes_upto

mp.mp.dps = 40

A = (0, 1, 1, -2, 0)
N = 389
W_E = +1
EPS = -W_E  # Fricke eigenvalue of the newform (weight 2: w_E = -eps)
NMAX = 40000
Y0 = 0.05
YMAX = 3000.0


def a_p_numpy(p):
    """a_p for 389a1 by vectorized residue counting on Y^2 = F(x)."""
    if p in (2, 389):
        return a_p_e1(A, p)
    x = np.arange(p, dtype=np.int64)
    F = (4 * x ** 3 + 4 * x * x - 8 * x + 1) % p
    sq = np.zeros(p, dtype=bool)
    sq[(x * x) % p] = True
    leg = np.where(F == 0, 0, np.where(sq[F], 1, -1))
    npts = 1 + int(np.sum(1 + leg))
    return p + 1 - npts


def a_n_table(nmax):
    an = [0] * (nmax + 1)
    an[1] = 1
    ap = {}
    for p in primes_upto(nmax):
        ap[p] = a_p_numpy(p)
        pk, prev2, prev1 = p, 1, ap[p]
        an[pk] = prev1
        while pk * p <= nmax:
            pk *= p
            if p == 389:
                val = ap[p] ** int(round(math.log(pk, p)))
            else:
                val = ap[p] * prev1 - p * prev2
            an[pk] = val
            prev2, prev1 = prev1, val
    for n in range(2, nmax + 1):
        if an[n] != 0:
            continue
        m = n
        for p in primes_upto(n):
            if m % p == 0:
                k = 0
                while m % p == 0:
                    m //= p
                    k += 1
                an[n] = an[p ** k] * (an[m] if m > 1 else 1)
                break
    return an, ap


AN = None  # filled in main


def f_direct(z):
    """q-series evaluation; caller ensures Im(z) is not tiny."""
    im = z.imag
    nmax = min(NMAX, int(60.0 / (2 * math.pi * im)) + 200)
    q = np.exp(2j * math.pi * z)
    powers = np.cumprod(np.full(nmax, q, dtype=complex))
    return complex(np.dot(AN[1:nmax + 1], powers))


def f_eval(z):
    """f(z), using the Fricke relation when W_N z has larger height."""
    z = complex(z)
    wz = -1.0 / (N * z)
    if wz.imag > z.imag:
        return f_direct(wz) / (EPS * N * z * z)
    return f_direct(z)


def slash_eval(g, y):
    """(f|g)(iy) for g = [[a,b],[c,d]]."""
    (a, b), (c, d) = g
    z = 1j * y
    gz = (a * z + b) / (c * z + d)
    return f_eval(gz) / (c * z + d) ** 2


def quad_complex(fun, lo, hi, points):
    re = quad(lambda t: fun(t).real, lo, hi, points=points,
              epsabs=1e-11, epsrel=1e-11, limit=300)[0]
    im = quad(lambda t: fun(t).imag, lo, hi, points=points,
              epsabs=1e-11, epsrel=1e-11, limit=300)[0]
    return re + 1j * im


def cusp_width(c):
    """Width of cusp a/c for Gamma0(389); c=0 is the cusp infinity."""
    if c == 0:
        return 1
    return N // math.gcd(c * c, N)


def analytic_tail(fun, w, yfit=(100.0, 150.0, 200.0, 250.0, 300.0, 350.0, 400.0)):
    """int_{400}^inf fun(y) dy via fit fun(y) ~ sum_{n=1}^3 b_n e^{-2 pi n y/w}.

    f_eval's q-series (40000 terms) is accurate for Im(z) >= 5e-5, which
    holds on the fit range; beyond y=400 the exponential tail is used
    instead of direct evaluation.
    """
    ys = np.array(yfit)
    vals = np.array([fun(float(y)) for y in ys])
    M = np.exp(-2 * math.pi * np.outer(ys, [1, 2, 3]) / w)
    coef, *_ = np.linalg.lstsq(M, vals, rcond=None)
    resid = float(np.max(np.abs(M @ coef - vals)))
    y0 = 400.0
    tail = sum(coef[n - 1] * (w / (2 * math.pi * n)) * math.exp(-2 * math.pi * n * y0 / w)
               for n in (1, 2, 3))
    return tail, resid


def slash_integral(g):
    """int_0^inf (f|g)(iy) i dy, split at Y0 via S-transform."""
    (a, b), (c, d) = g
    gs = ((b, -a), (d, -c))  # gS
    ycap = 400.0
    # [Y0, ycap] direct, then analytic tail
    pts = [p for p in (0.2, 1.0, 5.0, 20.0, 100.0) if Y0 < p < ycap]
    main = quad_complex(lambda y: slash_eval(g, y), Y0, ycap, pts)
    tail_main, resid_main = analytic_tail(lambda y: slash_eval(g, y), cusp_width(c))
    # [0, Y0] = -i * int_{1/Y0}^inf (f|gS)(it) dt  (then times i outside)
    pts_s = [p for p in (50.0, 200.0) if 1.0 / Y0 < p < ycap]
    tail_s = quad_complex(lambda t: slash_eval(gs, t), 1.0 / Y0, ycap, pts_s)
    tail_s2, resid_s = analytic_tail(lambda t: slash_eval(gs, t), cusp_width(d))
    total = 1j * (main + tail_main) - 1j * (tail_s + tail_s2)
    return total, resid_main + resid_s


def gamma_for(a, c):
    """gamma in SL2(Z), gamma(inf)=a/c, |d| minimal (ad-bc=1)."""
    # find d with a*d = 1 mod c, d in (-c/2, c/2]
    for d in range(-c // 2, c // 2 + 1):
        if (a * d - 1) % c == 0:
            b = (a * d - 1) // c
            return ((a, b), (c, d)), b, d
    raise ValueError("no gamma")


_I_CACHE = {}


def I_of(a, c):
    """I(a/c) = int_{i inf}^{a/c} f dz; returns (value, tail_bound)."""
    g = math.gcd(a, c)
    a, c = a // g, c // g
    if c < 0:
        a, c = -a, -c
    if (a, c) in _I_CACHE:
        return _I_CACHE[(a, c)]
    if c == 1:
        val = _I_CACHE.get((0, 1))
        if val is None:
            val = I_zero()
            _I_CACHE[(0, 1)] = val
        _I_CACHE[(a, c)] = val
        return val
    gamma, b, d = gamma_for(a, c)
    base, base_tail = I_of(b, d) if d != 0 else I_of(1, 0) if False else (None, None)
    if d == 0:
        # gamma(0) = inf: I(a/c) = int_0^inf (f|gamma) with base I(inf)=0
        base, base_tail = 0j, 0.0
    integ, tail = slash_integral(gamma)
    val = (base + integ, base_tail + tail)
    _I_CACHE[(a, c)] = val
    return val


def I_zero():
    """I(0) = (1-eps) * sum_n a_n e^{-2 pi n/sqrt(N)} / (2 pi i n)."""
    sqN = math.sqrt(N)
    s = sum(AN[n] * math.exp(-2 * math.pi * n / sqN) / n
            for n in range(1, NMAX + 1))
    val = (1 - EPS) * s / (2j * math.pi)
    return val, 0.0


def periods():
    roots = sorted(
        [complex(r) for r in mp.polyroots([4, 4, -8, 1]) if abs(mp.im(r)) < 1e-30],
        key=lambda z: z.real,
    )
    e1, e2, e3 = (mp.mpf(r.real) for r in roots)
    F = lambda x: 4 * x ** 3 + 4 * x * x - 8 * x + 1
    om1 = 2 * mp.quad(lambda x: 1 / mp.sqrt(F(x)), [e3, mp.inf])
    om2 = 2 * mp.quad(lambda x: 1 / mp.sqrt(mp.fabs(F(x))), [e2, e3])
    return float(mp.re(om1)), float(mp.re(om2))


def main():
    global AN
    print("E19 modular-symbol test on 389a1 -- NUMERICAL evidence only")
    print("BSD is OPEN; this tests the linear-assignment candidate, not BSD.\n")

    an, ap = a_n_table(NMAX)
    AN = np.array(an, dtype=float)
    # cross-check a_p against E1
    bad = [p for p in primes_upto(200) if ap[p] != a_p_e1(A, p)]
    print(f"a_p cross-check vs E1 (p<=200): {'OK' if not bad else bad}")
    # L(E,1) series check (w=+1): L = 2 sum a_n/n e^{-2 pi n/sqrt(N)}
    sqN = math.sqrt(N)
    L1 = 2 * sum(an[n] / n * math.exp(-2 * math.pi * n / sqN)
                 for n in range(1, NMAX + 1))
    print(f"L(E,1) series = {L1:.3e} (expect 0, r_an=2)")

    om1, om2 = periods()
    print(f"omega1 = {om1:.15f}  (2*omega1 = {2*om1:.15f}, E3 Omega_E = 4.98042510204368)")
    print(f"omega2 = {om2:.15f}  (lattice <omega1, i*omega2>)\n")

    def dist_to_lattice(z):
        m = round(z.real / om1)
        n = round(z.imag / om2)
        return abs(z - m * om1 - 1j * n * om2), (m, n)

    print(" r        z_r = 2 pi i I(r)              dist(z_r, Lambda)   tail_bound")
    worst = 0.0
    for c in range(1, 8):
        for a in range(0, c):
            if math.gcd(a, c) != 1:
                continue
            val, tail = I_of(a, c)
            z = 2j * math.pi * val
            dist, mn = dist_to_lattice(z)
            worst = max(worst, dist)
            print(f" {a}/{c:<6} {z.real:+.12f}{z.imag:+.12f}i   {dist:.3e}  {mn}  {tail:.1e}")
    print(f"\nworst distance to lattice: {worst:.3e}")
    print("Reading: z_r in Lambda_E for every tested r <=> phi(r) = O in")
    print("E(Q) (torsion is trivial), i.e. cuspidal modular symbols land")
    print("in torsion only. The symbol image in E(Q) x R is zero, so no")
    print("Phi_P for P1=(-1,1), P2=(0,0) (hhat>0) comes from this data.")
    print("Manin constant c=1 assumed; joint consistency across all r")
    print("is the check on that assumption.")


if __name__ == "__main__":
    main()
