#!/usr/bin/env python3
"""Layer 3 falsifier: topology of U_S -> zeta(1-i tau)/zeta(1+i tau).

U_Y(tau) = prod_{p<=Y} (1-p^{-1-i tau})/(1-p^{-1+i tau}),  u(tau) = zeta(1-i tau)/zeta(1+i tau).
Checks (numerical evidence only):
 1. pointwise phase error |U_Y(tau)-u(tau)| vs Y, tau in {0.01,0.1,0.5,1,14}
 2. near tau=0: U_Y(0)=1 exactly, u(tau)->-1 as tau->0  => sup_tau error stays ~2 (no operator norm)
 3. delay pairing vs bump g (support |u|<=2.2): truncated seam sum is eventually EXACT
    (g(k log p)=0 for p>e^2.2), unconditional pairing convergence
 4. compensator pairing (1/2pi) int hline_g(tau) 2 sigma/(sigma^2+tau^2) dtau -> g(0) as sigma->0
    (model: hline_g(tau)=int g(u) cos(tau u) du for even g; limit value int g /? -- reported raw)
Deterministic; mpmath zeta at 30 dps for the limit symbol only (no zeros used).
"""
import math, time
import mpmath as mp

mp.mp.dps = 30
t0 = time.time()

def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))
    return [i for i in range(n + 1) if sieve[i]]

PRIMES = primes_upto(2_000_000)
LOGP = [math.log(p) for p in PRIMES]

def U(Y, tau):
    # exp(sum log factors), complex
    s = 0j
    for p, lp in zip(PRIMES, LOGP):
        if p > Y:
            break
        a = math.exp(-lp)  # 1/p
        s += mp.log(1 - a * mp.e ** (-1j * tau * lp)) - mp.log(1 - a * mp.e ** (1j * tau * lp))
    return mp.e ** s

def u_limit(tau):
    return mp.zeta(1 - 1j * tau) / mp.zeta(1 + 1j * tau)

print("== 1. pointwise phase error |U_Y(tau) - u(tau)| ==")
for tau in [0.01, 0.1, 0.5, 1.0, 14.0]:
    ul = u_limit(tau)
    row = []
    for Y in [100, 1000, 10000, 100000, 1000000]:
        row.append(f"Y={Y}: {float(abs(U(Y, tau) - ul)):.6f}")
    print(f"tau={tau:>5}: |u|={float(abs(ul)):.12f}  " + "  ".join(row))

print("\n== 2. near tau=0: no operator-norm convergence ==")
print(f"U_Y(0) = {U(100000, 0.0)}  (exactly 1 for every Y)")
for tau in [0.1, 0.01, 0.001, 0.0001]:
    print(f"u({tau}) = {u_limit(tau)}   |u-1| = {float(abs(u_limit(tau)-1)):.6f}")
# sup error lower bound: at tau_Y small enough U_Y(tau_Y)~1 while u(tau_Y)~-1
for Y in [1000, 100000]:
    best = max((abs(U(Y, t) - u_limit(t)), t) for t in [10 ** (-k / 2) for k in range(2, 13)])
    print(f"Y={Y}: max sampled |U_Y-u| = {float(best[0]):.6f} at tau={best[1]:.2e}")

print("\n== 3. delay pairing: eventually exact (unconditional) ==")
def bump(u, R=2.2):
    if abs(u) >= R:
        return 0.0
    x = u / R
    return math.exp(-1.0 / (1 - x * x))
def seam(Y):
    # -2 sum_{p<=Y,k} log p * p^{-(k+1)} * g((k+1) log p)   [layer-1 pairing / (2pi) form, even g]
    tot = 0.0
    for p, lp in zip(PRIMES, LOGP):
        if p > Y:
            break
        k = 1
        while k * lp < 2.2:
            tot += lp * p ** (-k) * bump(k * lp)
            k += 1
    return -2.0 * tot
full = seam(10 ** 9)
for Y in [2, 3, 5, 7, 11, 100]:
    print(f"Y={Y}: pairing={seam(Y):.15f}  diff vs full={seam(Y)-full:.3e}")
print(f"e^2.2 = {math.e**2.2:.4f}: primes beyond contribute exactly 0")

print("\n== 4. compensator pairing vs sigma (pairComp pole term) ==")
# hline_g(tau) = int g(u) cos(tau u) du (even g); pairing = (1/2pi) int hline_g(tau) 2s/(s^2+tau^2) dtau
# closed form: = int g(u) e^{-sigma |u|} du  (Poisson kernel); -> int g as sigma->0
def comp(sigma):
    N = 20000
    h = 4.4 / N
    return sum(bump(-2.2 + (i + 0.5) * h) * math.exp(-sigma * abs(-2.2 + (i + 0.5) * h)) for i in range(N)) * h
intg = comp(0.0)
print(f"int g = {intg:.12f}")
for sigma in [1.0, 0.3, 0.1, 0.03, 0.01]:
    print(f"sigma={sigma}: compensator pairing={comp(sigma):.12f}  diff={comp(sigma)-intg:.3e}")

print(f"\nruntime_seconds={time.time()-t0:.3f}")
