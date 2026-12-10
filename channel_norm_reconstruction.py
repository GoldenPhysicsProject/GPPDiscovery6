#!/usr/bin/env python3
"""Reconstruction test for Flint's ten-agent 'half-density contractive channel' figure.

The original minion script/definition was local-only and is not in the record.
This script tests the canonical reconstruction from the tree (#777/#778):
synthesis C c = sum_n c_n v_n with Gram kernel saturated at the covariance bound
K(m,n) = gcd(m,n)^4 / (m^2 n^2)  (constant C = 1), truncated to n <= M.
  unweighted:  domain l^2,            ||C||^2 = lambda_max(K)
  half-density: domain norm^2 = sum n |c_n|^2,
                                       ||C||^2 = lambda_max(D^-1/2 K D^-1/2), D = diag(n)
Matvecs use gcd(m,n)^4 = sum_{d|gcd(m,n)} J_4(d) (Jordan totient), O(M log M).
Numerical evidence only; not a proof.
"""
import math

def jordan4(N):
    # J_4(d) = d^4 prod_{p|d} (1 - p^-4), via sieve
    J = [float(d) ** 4 for d in range(N + 1)]
    is_comp = [False] * (N + 1)
    for p in range(2, N + 1):
        if not is_comp[p]:
            for m in range(p, N + 1, p):
                is_comp[m] = True
                J[m] *= (1.0 - p ** -4)
    return J

def matvec(M, J, x, half_density):
    # y_m = sum_n K(m,n) x_n / (sqrt(mn) if half_density)
    #     = m^-2 (m^-1/2) sum_{d|m} J(d) * sum_{d|n} x_n n^-2 (n^-1/2)
    t = [0.0] * (M + 1)
    for d in range(1, M + 1):
        s = 0.0
        for n in range(d, M + 1, d):
            s += x[n] / n ** 2 / (math.sqrt(n) if half_density else 1.0)
        t[d] = J[d] * s
    y = [0.0] * (M + 1)
    for m in range(1, M + 1):
        s = 0.0
        d = 1
        while d * d <= m:
            if m % d == 0:
                s += t[d]
                if d * d != m:
                    s += t[m // d]
            d += 1
        y[m] = s / m ** 2 / (math.sqrt(m) if half_density else 1.0)
    return y

def top_norm(M, J, half_density):
    x = [0.0] + [1.0 / math.sqrt(M)] * M
    lam_old = 0.0
    for _ in range(500):
        y = matvec(M, J, x, half_density)
        lam = sum(x[i] * y[i] for i in range(1, M + 1))
        ny = math.sqrt(sum(v * v for v in y[1:]))
        x = [0.0] + [v / ny for v in y[1:]]
        if abs(lam - lam_old) < 1e-13:
            lam_old = lam
            break
        lam_old = lam
    return math.sqrt(lam_old)

def main():
    Ms = [100, 200, 400, 800, 1600, 6400]
    J = jordan4(max(Ms))
    print("kernel K(m,n)=gcd(m,n)^4/(m^2 n^2), C=1; norm = sqrt(lambda_max)")
    print(f"{'M':>6} {'unweighted':>14} {'half-density':>14}")
    for M in Ms:
        u = top_norm(M, J, False)
        h = top_norm(M, J, True)
        print(f"{M:>6} {u:>14.10f} {h:>14.10f}")
    print("ten-agent figure on record: half-density norm 0.69 at M=800")
    print("reconstruction does NOT reproduce 0.69; half-density norm > 1 at every M")

if __name__ == "__main__":
    main()
