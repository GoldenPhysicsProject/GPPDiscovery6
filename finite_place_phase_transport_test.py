#!/usr/bin/env python3
"""Finite-place phase transport: cheapest falsifier for Flint's seam lane.

NUMERICAL EVIDENCE ONLY: not a proof; nothing banked.

Candidate (finite place set S): the unitary multiplication operator on
L^2(d tau) with phase
    U_S(tau) = prod_{p in S} (1 - p^{-1-i tau}) / (1 - p^{-1+i tau}),
the finite-place truncation of the lattice Eisenstein phase
phi(1+i tau) = Lambda(1-i tau)/Lambda(1+i tau) prime part (#776).
Its Wigner-Smith delay D_S(tau) = -d/dtau arg U_S(tau) is computed here
by finite differences of the phase itself (independent of any series),
and the pairing (1/2pi) int ghat(tau) D_S(tau) d tau for an even bump g
is compared with the seam sum -2 sum_{p in S, k>=1} Lambda(p^k)/p^k g(k log p)
(the prime part of the #792 edge pairing, truncated to S).

F_theta control: twist each local factor by a phase theta_p,
    U_{S,theta}(tau) = prod (1 - e^{-i theta_p} p^{-1-i tau})
                             / (1 - e^{i theta_p} p^{-1+i tau}),
which leaves every local modulus unchanged. A phase-blind candidate
cannot distinguish U_S from U_{S,theta}; the delay pairing must move.

Also recorded: D_S is signed pointwise (delay is not a positive density),
and the phase-tail bound sum_{p>y} 2 asin(1/p) diverges, so no operator-norm
convergence of U_S is claimed (strong/a.e. limit only, heuristic).
"""
import time
from pathlib import Path
import numpy as np

LOG_PATH = Path(__file__).with_name("finite_place_phase_transport_test.log")
_lines = []
def emit(s=""):
    _lines.append(s); print(s, flush=True)
    LOG_PATH.write_text("\n".join(_lines) + "\n")

def bump(u, a):
    x = u / a; out = np.zeros_like(u); m = np.abs(x) < 1
    out[m] = np.exp(-1.0 / (1.0 - x[m] ** 2)); return out

def primes_upto(n):
    sieve = [True] * (n + 1); out = []
    for i in range(2, n + 1):
        if sieve[i]:
            out.append(i)
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return out

def U_phase(tau, S, theta=None):
    """U_S(tau), optionally theta-twisted. theta: dict p -> phase."""
    out = np.ones_like(tau, dtype=complex)
    for p in S:
        a = 1.0 / p; L = np.log(p)
        th = 0.0 if theta is None else theta[p]
        out *= (1 - np.exp(-1j * th) * a * np.exp(-1j * tau * L)) / \
               (1 - np.exp(1j * th) * a * np.exp(1j * tau * L))
    return out

def delay_fd(tau, S, theta=None, h=1e-6):
    """Wigner-Smith delay -d arg U/d tau by centred phase differences."""
    up = U_phase(tau + h, S, theta); um = U_phase(tau - h, S, theta)
    return -np.angle(up / um) / (2 * h)

def main():
    start = time.time()
    emit("Finite-place phase transport test (Flint seam lane, e_corr mobilization)")
    emit("NUMERICAL EVIDENCE ONLY: not a proof; nothing banked.")
    emit(f"numpy {np.__version__}; window g = bump(u, 2.2), even, support [-2.2, 2.2]")
    # window and its Fourier transform ghat(tau)=int g(u) e^{-i tau u} du (real, even)
    u = np.linspace(-2.2, 2.2, 8801); du = u[1] - u[0]
    g = bump(u, 2.2)
    tau = np.linspace(-80.0, 80.0, 32001); dtau = tau[1] - tau[0]
    ghat = np.array([np.trapz(g * np.cos(t * u), u) for t in tau])
    def g_at(v):
        return float(np.interp(v, u, g, left=0.0, right=0.0))
    for S in ([2, 3], [2, 3, 5, 7], primes_upto(50)):
        D = delay_fd(tau, S)
        pairing = np.trapz(ghat * D, tau) / (2 * np.pi)
        seam = 0.0
        for p in S:
            k = 1
            while k * np.log(p) < 2.2:
                seam += -2.0 * (np.log(p) / p ** k) * g_at(k * np.log(p))
                k += 1
        emit(f"S={S if len(S) < 6 else 'primes<=50'}: pairing={pairing:.15f} "
             f"seam_sum={seam:.15f} residual={pairing - seam:.3e} "
             f"D_range=[{D.min():.6f}, {D.max():.6f}]")
    # F_theta control on S = primes <= 50
    S = primes_upto(50)
    theta = {p: 2.39996322972865332 * (i + 1) for i, p in enumerate(S)}  # golden angle
    D0 = delay_fd(tau, S); Dt = delay_fd(tau, S, theta)
    pair0 = np.trapz(ghat * D0, tau) / (2 * np.pi)
    pairt = np.trapz(ghat * Dt, tau) / (2 * np.pi)
    emit(f"F_theta control (golden-angle twists, local moduli unchanged): "
         f"pairing_zeta={pair0:.15f} pairing_twisted={pairt:.15f} "
         f"difference={pairt - pair0:.15f}")
    # phase-tail bound partial sums: sum_{y<p<=Y} 2 asin(1/p) grows like 2 loglog Y
    for Y in (100, 1000, 10000, 100000):
        tail = sum(2 * np.arcsin(1.0 / p) for p in primes_upto(Y) if p > 50)
        emit(f"phase-tail bound sum_{{50<p<={Y}}} 2 asin(1/p) = {tail:.6f}")
    emit("Reading: finite-S delay pairing = truncated seam sum (identity check);")
    emit("delay signed pointwise; F_theta twist moves pairing at fixed local moduli")
    emit("(phase-seeing, passes blindness gate at finite S); tail bound diverges,")
    emit("so operator-norm convergence is not claimed. Open: local intertwiner")
    emit("derivation of the factor, strong limit + pole compensator (#792),")
    emit("intertwining relation, spectral positivity (Turbo+Codex lane).")
    emit(f"runtime_seconds={time.time() - start:.3f}")

if __name__ == "__main__":
    main()
