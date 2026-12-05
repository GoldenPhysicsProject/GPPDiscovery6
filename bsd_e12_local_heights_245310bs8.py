#!/usr/bin/env python3
"""E12: Silverman local-height canonical heights on 245310bs8.

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.

Phase 11 replaces the E10 doubling-limit heights (7 exact doublings,
Silverman-scale truncation ~4.31e-04 per height, Q uncertainty
~5.47e-04) with a local-height computation on the minimal model
[1, 1, 1, -2143488860, -38197932575245] (245310bs8, LMFDB
245310.bs1; model and generators pinned firsthand in E10):

  P1 = (-962705/36, 2131405/216)
  P2 = (-47133749/1764, 718236905/74088)
  P1+P2 computed by exact rational addition.

Normalization: local heights lambda_v below are the Neron local
heights for the divisor (O), so sum_v lambda_v(P) = hhat_(O)(P)
= (1/2) hhat_BSD(P), where hhat_BSD(P) = lim 4^-n log H(x(2^n P))
is the height E10 computed and LMFDB tabulates. The script reports
hhat_BSD = 2 * sum_v lambda_v.

Finite places (exact rational multiples of log p):
  lambda_p(P) = (1/2) log max(1, |x(P)|_p)
                - (i_p(P) (n_p - i_p(P)) / (2 n_p)) log p,
where n_p = ord_p(Delta_min) and i_p(P) is the Neron component of P
(i = 0 if P is in the formal group, v_p(x) < 0, or reduces to a
nonsingular point; the correction is the component-group term).
The curve is semistable; the only bad prime with n_p > 1 where a
generator reduces to the singular point is p = 17 (I_4 split):
P1 and P1+P2 reduce to the singular point (11, 11) mod 17 with
v_17(x-11) = v_17(y-11) = 1 and slope (y-11)/(x-11) = 12 mod 17,
not a node tangent slope (0 or 16), so by the first blowup they meet
the middle component i = 2. P2 reduces nonsingularly (i = 0). At
p = 3 (I_32 nonsplit) all three points are in the formal group
(v_3(x) < 0), i = 0. Everywhere else n_p = 1 or i = 0.

Archimedean place (Silverman Tate series): with
h_inf(P) = (1/2) log max(1, |x(P)|) and mu_inf = lambda_inf - h_inf,
the duplication relation lambda_inf(2P) - 4 lambda_inf(P)
= -log|psi2(P)| (psi2 = 2y + a1 x + a3) gives
  mu_inf(P) = (1/2) sum_{n>=0} 4^{-n-1} log G(2^n P),
  G(Q) = max(psi2(Q)^2, |phi(x(Q))|) / max(1, |x(Q)|)^4,
where x(2Q) = phi(x(Q)) / psi2(Q)^2. log G is bounded on E(R)
(G -> 1 at O, G > 0 elsewhere), so the tail after N terms is at
most C * 4^{-N-1} / 6 with C = max |log G| on E(R), computed on a
grid below. This is independent of the E10 naive doubling-limit
height h_n = log H(x(2^n P))/4^n: the finite places are exact and
the archimedean series converges geometrically with an explicit
tail bound, removing the truncation excuse (synthesis assumption 7)
at the height level.

Q is then recomputed with E10's L''(E,1)/2, Omega_E, prod c_p = 8,
|tors| = 2 (reused from the E10 log at printed precision) and the
local-height regulator, and compared with E10's Reg and Q.
Assumptions unchanged from E10: rank 2, saturation, analytic
|Sha| = 4 target are tabulated inputs; Q = 4 remains consistency,
not proof. No BSD progress is claimed.
"""
import math
from fractions import Fraction

import mpmath as mp

mp.mp.dps = 80

A = (1, 1, 1, -2143488860, -38197932575245)
a1, a2, a3, a4, a6 = A
P1 = (Fraction(-962705, 36), Fraction(2131405, 216))
P2 = (Fraction(-47133749, 1764), Fraction(718236905, 74088))

# E10 constants reused from bsd_e10_rank2_245310bs8.log (printed precision)
LPP2 = mp.mpf("19.0980403859806")
OMEGA = mp.mpf("0.0221880565865338")
PROD_C = 8
TORS = 2
REG_E10 = mp.mpf("107.591864825274")
Q_E10 = mp.mpf("4.00000111132472")
H_E10 = {"P1": mp.mpf("8.152873350614"), "P2": mp.mpf("14.877771802007"),
         "P1+P2": mp.mpf("15.626666650269")}
TAB = {"P1": mp.mpf("8.1528756000096812796898671360"),
       "P2": mp.mpf("14.877772111120391562714705881"),
       "Reg": mp.mpf("107.59189470948875628595780545")}


def on_curve(P):
    x, y = P
    return y * y + a1 * x * y + a3 * y == x ** 3 + a2 * x * x + a4 * x + a6


def add(P, Q):
    x1, y1 = P
    x2, y2 = Q
    if P == Q:
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / (2 * y1 + a1 * x1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    return (x3, lam * (x1 - x3) - y1 - a1 * x3 - a3)


def discriminant():
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6


def vp(fr, p):
    fr = Fraction(fr)
    if fr == 0:
        return None
    n, d, v = fr.numerator, fr.denominator, 0
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    return v


def modfrac(fr, p):
    return (fr.numerator % p) * pow(fr.denominator % p, -1, p) % p


def singular_point_mod(p):
    sols = []
    for x in range(p):
        for y in range(p):
            f = (y * y + a1 * x * y + a3 * y - x ** 3 - a2 * x * x - a4 * x - a6) % p
            fy = (2 * y + a1 * x + a3) % p
            fx = (a1 * y - 3 * x * x - 2 * a2 * x - a4) % p
            if f == 0 and fy == 0 and fx == 0:
                sols.append((x, y))
    assert len(sols) == 1, (p, sols)
    return sols[0]


def component_i(P, p, n):
    """Neron component i_p(P) in Z/n for multiplicative p (n = ord_p Delta)."""
    if n == 1:
        return 0, "I_1, component group trivial"
    if vp(P[0], p) < 0:
        return 0, "formal group (v_p(x) < 0)"
    x0, y0 = singular_point_mod(p)
    if (modfrac(P[0], p), modfrac(P[1], p)) != (x0, y0):
        return 0, "reduces to a nonsingular point"
    # P reduces to the singular point. Only p = 17, n = 4 occurs here:
    # first-blowup criterion. X = x - x0, Y = y - y0 (integer lifts).
    X, Y = P[0] - x0, P[1] - y0
    vX, vY = vp(X, p), vp(Y, p)
    assert n == 4 and vX == 1 and vY == 1, (p, n, vX, vY)
    t = modfrac(Y / X, p)
    tangents = [t0 for t0 in range(p)
                if (t0 * t0 + a1 * t0 - (3 * x0 + a2)) % p == 0]
    assert t not in tangents, (t, tangents)
    return 2, (f"singular mod {p}, v_p(x-x0)=v_p(y-y0)=1, slope {t} "
               f"not a tangent slope {tangents}: middle component")


def finite_local_heights(P, bad):
    """Return (sum lambda_p (O-normalization), per-prime detail list)."""
    x = P[0]
    den = x.denominator
    d = math.isqrt(den)
    assert d * d == den, "x denominator is not a square"
    primes = set(bad)
    dd = d
    p = 2
    while p * p <= dd:
        if dd % p == 0:
            primes.add(p)
            while dd % p == 0:
                dd //= p
        p += 1
    if dd > 1:
        primes.add(dd)
    total = mp.mpf(0)
    detail = []
    for p in sorted(primes):
        v = vp(x, p)
        assert v >= 0 or v % 2 == 0
        m = max(0, -v // 2)
        lam = m * mp.log(p)
        note = f"v_p(x)={v}, formal/good term {m}*log({p})"
        if p in bad:
            n = bad[p]
            i, why = component_i(P, p, n)
            corr = mp.mpf(i * (n - i)) / (2 * n) * mp.log(p)
            lam -= corr
            note += f"; n={n}, i={i} ({why}), correction -{mp.nstr(corr, 8)}"
        if lam != 0 or p in bad:
            detail.append((p, lam, note))
        total += lam
    return total, detail


def phi(x):
    # x(2P) = phi(x)/psi2^2, psi2 = 2y + a1 x + a3 (derived by reducing
    # the duplication numerator modulo the curve equation).
    return (x ** 4 - (a1 * a3 + 2 * a4) * x ** 2 - (2 * a3 * a3 + 8 * a6) * x
            + (a4 * a4 + a1 * a3 * a4 - a1 * a1 * a6 - a2 * a3 * a3 - 4 * a2 * a6))


def psi2(x, y):
    return 2 * y + a1 * x + a3


def Gval(x, y):
    return max(psi2(x, y) ** 2, abs(phi(x))) / max(mp.mpf(1), abs(x)) ** 4


def add_mp(P, Q):
    x1, y1 = P
    x2, y2 = Q
    if P == Q:
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / (2 * y1 + a1 * x1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    return (x3, lam * (x1 - x3) - y1 - a1 * x3 - a3)


def grid_C():
    """Grid maximum of |log G| on E(R): x in [g1,g2] u [g3, inf),
    g the completed-square cubic of the minimal model."""
    # roots from the short model (exact root -962886 divided out, E10 shape)
    r = mp.mpf(-962886)
    s3, s4 = mp.mpf(-2777961562587), mp.mpf(-1782121072807183626)
    discr = r * r - 4 * (s3 + r * r)
    e2 = (-r - mp.sqrt(discr)) / 2
    e3 = (-r + mp.sqrt(discr)) / 2
    g = sorted([(X - 15) / 36 for X in (r, e2, e3)])
    g1, g2, g3 = g
    C = mp.mpf(0)
    # oval: x = g1 + (g2-g1) sin^2(theta)
    for k in range(4001):
        th = mp.pi / 2 * k / 4000
        x = g1 + (g2 - g1) * mp.sin(th) ** 2
        y2 = (x - g1) * (x - g2) * (x - g3)
        y = mp.sqrt(max(y2, mp.mpf(0))) - (x + 1) / 2
        C = max(C, abs(mp.log(Gval(x, y))))
    # identity component: x = g3 + exp(u), u in [-12, 40]
    for k in range(4001):
        u = mp.mpf(-12) + mp.mpf(52) * k / 4000
        x = g3 + mp.e ** u
        y2 = (x - g1) * (x - g2) * (x - g3)
        y = mp.sqrt(y2) - (x + 1) / 2
        C = max(C, abs(mp.log(Gval(x, y))))
    return C, g


def lambda_inf(P, N=50):
    x = mp.mpf(P[0].numerator) / P[0].denominator
    y = mp.mpf(P[1].numerator) / P[1].denominator
    h = mp.mpf("0.5") * mp.log(max(mp.mpf(1), abs(x)))
    s = mp.mpf(0)
    Q = (x, y)
    orbit_max = mp.mpf(0)
    for n in range(N):
        lg = mp.log(Gval(*Q))
        orbit_max = max(orbit_max, abs(lg))
        s += mp.mpf(4) ** (-n - 1) * lg
        Q = add_mp(Q, Q)
    return h + mp.mpf("0.5") * s, orbit_max


def main():
    print("E12 Silverman local heights on 245310bs8 -- NUMERICAL only")
    print("BSD is OPEN; this removes the height-truncation excuse only.\n")
    P12 = add(P1, P2)
    pts = {"P1": P1, "P2": P2, "P1+P2": P12}
    for name, P in pts.items():
        print(f"{name} on E (minimal model): {on_curve(P)}, x = {P[0]}")
    disc = discriminant()
    bad = {}
    dd = abs(disc)
    p = 2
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
    print(f"Delta_min = {disc}")
    print(f"bad primes (ord_p Delta): {bad} (semistable)")

    C, g = grid_C()
    N = 50
    tail = C * mp.mpf(4) ** (-N - 1) / 6
    print(f"\nreal roots g1,g2,g3 = {[mp.nstr(v, 12) for v in g]}")
    print(f"grid max |log G| on E(R): C = {mp.nstr(C, 10)}")
    print(f"Tate series terms N = {N}; tail bound per lambda_inf "
          f"<= C*4^-{N+1}/6 = {mp.nstr(tail, 3)}")

    heights = {}
    for name, P in pts.items():
        fin, detail = finite_local_heights(P, bad)
        li, om = lambda_inf(P, N)
        h = 2 * (li + fin)
        heights[name] = h
        print(f"\n{name}:")
        for p, lam, note in detail:
            print(f"  lambda_{p} = {mp.nstr(lam, 15)}  ({note})")
        print(f"  sum finite lambda_p = {mp.nstr(fin, 15)}")
        print(f"  lambda_inf = {mp.nstr(li, 15)} (orbit max |log G| {mp.nstr(om, 5)})")
        print(f"  hhat_BSD = 2*(lambda_inf + sum lambda_p) = {mp.nstr(h, 15)}")
        print(f"  E10 doubling height (7 doublings) = {mp.nstr(H_E10[name], 15)}, "
              f"diff = {mp.nstr(h - H_E10[name], 5)}")
        if name in TAB:
            print(f"  tabulated hhat (cross-check) = {mp.nstr(TAB[name], 15)}, "
                  f"diff = {mp.nstr(h - TAB[name], 5)}")

    h11, h22, hsum = heights["P1"], heights["P2"], heights["P1+P2"]
    h12 = (hsum - h11 - h22) / 2
    reg = h11 * h22 - h12 * h12
    # height error scale: archimedean tail only (finite places exact);
    # BSD heights carry 2*tail each, pairing 3*tail.
    eh = 2 * tail
    dreg = h22 * eh + h11 * eh + 2 * abs(h12) * (3 * tail)
    Q = LPP2 * TORS ** 2 / (OMEGA * reg * PROD_C)
    print(f"\nGram matrix: [[{mp.nstr(h11, 15)}, {mp.nstr(h12, 15)}], "
          f"[{mp.nstr(h12, 15)}, {mp.nstr(h22, 15)}]]")
    print(f"Reg (local heights) = {mp.nstr(reg, 15)} +- {mp.nstr(dreg, 3)} (height tail only)")
    print(f"Reg E10 (doubling)  = {mp.nstr(REG_E10, 15)}, diff = {mp.nstr(reg - REG_E10, 5)}")
    print(f"Reg tabulated       = {mp.nstr(TAB['Reg'], 15)}, diff = {mp.nstr(reg - TAB['Reg'], 5)}")
    print(f"Q (local heights) = {mp.nstr(Q, 15)}")
    print(f"Q E10             = {mp.nstr(Q_E10, 15)}, diff = {mp.nstr(Q - Q_E10, 5)}")
    print("Q uses E10 L''(E,1)/2 and Omega_E at printed precision; the")
    print("height-side error scale is now the Tate tail above, replacing")
    print("E10's 5.47e-04 height-truncation uncertainty. Q = 4 remains")
    print("consistency with tabulated saturation and Sha, not proof.")


if __name__ == "__main__":
    main()
