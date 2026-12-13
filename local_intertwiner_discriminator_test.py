#!/usr/bin/env python3
"""Layer-2 discriminator: local SL2(Qp) intertwiner vs layer-1 factor U_S.

Checks, all elementary closed forms (no zeros as input):
1. Spherical Gindikin-Karpelevich scalar c_p(T) = zeta_p(2iT)/zeta_p(1+2iT)
   vs layer-1 factor u_p(2T) = (1-p^{-1-2iT})/(1-p^{-1+2iT}):
   they differ; ratio is the explicit elementary factor below.
2. Tate gamma gamma_p(1+i tau) = (1-p^{-1-i tau})/(1-p^{i tau}) vs u_p(tau):
   differ by explicit elementary factor.
3. Boundary (noncompact picture) intertwining kernel is convolution:
   K(x,y) = |x-y|^{-1-nu} type; two-location form depends only on a-b.
   Modelled on R with kernel exp(-|x-y|) * cos(nu (x-y)) (separation-only):
   Q(a,b) computed by quadrature equals Q(a+t, b+t) and depends only on a-b.
4. Tensor product over distinct primes factorizes: mixed derivative
   d^2/(d theta_p d theta_q) of log pairing = 0 for p != q (finite diff).
"""
import cmath, math, time

t0 = time.time()

def zeta_p(p, s):
    return 1.0 / (1.0 - p ** (-s))

def u_p(p, tau):
    return (1 - p ** (-1 - 1j * tau)) / (1 - p ** (-1 + 1j * tau))

def c_p(p, T):  # spherical scalar, Eisenstein parameter s = 1/2 + iT
    return zeta_p(p, 2j * T) / zeta_p(p, 1 + 2j * T)

def gamma_p(p, s):  # unramified Tate gamma, tree local FE convention
    return (1 - p ** (-s)) / (1 - p ** (s - 1))

print("== 1. spherical c_p(T) vs layer-1 u_p(2T) ==")
for p in (2, 3, 5):
    for T in (0.7, 3.1, 14.0):
        c, u = c_p(p, T), u_p(p, 2 * T)
        ratio = u / c
        predicted = (1 - p ** (-2j * T)) / (1 - p ** (-1 + 2j * T))
        print(f"p={p} T={T}: |c|={abs(c):.12f} |u|={abs(u):.12f} "
              f"|u-c|={abs(u-c):.6e} ratio_resid={abs(ratio-predicted):.3e}")

print("== 2. Tate gamma_p(1+i tau) vs u_p(tau) ==")
for p in (2, 3, 5):
    for tau in (1.4, 6.2, 28.0):
        g, u = gamma_p(p, 1 + 1j * tau), u_p(p, tau)
        predicted = (1 - p ** (1j * tau)) / (1 - p ** (-1 + 1j * tau))
        print(f"p={p} tau={tau}: |gamma|={abs(g):.12f} |u|={abs(u):.12f} "
              f"|u-gamma|={abs(u-g):.6e} ratio_resid={abs(u/g-predicted):.3e}")

print("== 3. boundary convolution kernel: separation-only ==")
# Q(a,b) = int w(x) K(x-a) conj(K(x-b)) dx with K separation kernel;
# quadrature on grid; compare Q(a,b) vs Q(a+t,b+t) and vs function of a-b.
import numpy as np
x = np.linspace(-30, 30, 12001); dx = x[1] - x[0]
w = np.ones_like(x)  # no window: pure convolution
def K(z, nu=1.3):
    return np.exp(-np.abs(z)) * np.cos(nu * z)
def Q(a, b):
    return float(np.sum(w * K(x - a) * K(x - b)) * dx)
for a, b in ((0.0, math.log(3)), (math.log(2), math.log(3)), (1.0, 2.5)):
    print(f"Q({a:.6f},{b:.6f})={Q(a,b):.12f} Q(a+2.7,b+2.7)={Q(a+2.7,b+2.7):.12f} "
          f"diff={abs(Q(a,b)-Q(a+2.7,b+2.7)):.3e} (grid truncation only)")

print("== 4. tensor factorization across primes: mixed derivative ==")
def pairing(thetas, primes=(2, 3, 5, 7)):
    # delay pairing of product symbol with per-prime twists: additive in p
    total = 0.0
    for th, p in zip(thetas, primes):
        for k in range(1, 60):
            total += -2 * math.log(p) * p ** (-k) * math.exp(-(k * math.log(p))**2 / 8) * math.cos(k * th)
    return total
h = 1e-4
base = [0.3, -0.7, 1.1, 0.5]
for i in range(4):
    for j in range(4):
        if i == j: continue
        def f(di, dj):
            th = base.copy(); th[i] += di; th[j] += dj; return pairing(th)
        mixed = (f(h, h) - f(h, -h) - f(-h, h) + f(-h, -h)) / (4 * h * h)
        print(f"d2/dtheta_{i}dtheta_{j} = {mixed:.3e}")
print(f"runtime_seconds={time.time()-t0:.3f}")
