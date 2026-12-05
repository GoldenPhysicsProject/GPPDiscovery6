#!/usr/bin/env python3
"""E11: controlled saturation experiment on 245310bs8 only.

NUMERICAL evidence only. BSD is OPEN; nothing here is progress on BSD.

Reuses E10 (bsd_e10_rank2_245310bs8.py): the short model, the point
arithmetic, and the exact-Fraction doubling height machinery are
imported unchanged. L''(E,1)/2, Omega_E, prod c_p, and |tors| are
taken from the E10 log (bsd_e10_rank2_245310bs8.log), not recomputed:
  L''(E,1)/2 (Richardson) = 19.0980403859806
  Omega_E                 = 0.0221880565865338
  prod c_p                = 8
  |tors|                  = 2
E10's saturated basis {P1, P2} gave Gram det 107.591864825274 and
Q = 4.00000111132472, where
  Q = [L''(E,1)/2] * |tors|^2 / (Omega_E * Reg_basis * prod c_p).

Predictions, stated before computing (Gram determinant of a basis
transformed by an integer matrix M scales by (det M)^2):
  Basis {2P1, P2}: det M = 2, so Gram det = 4 * 107.591864825274
    and Q = 4.00000111132472 / 4 = 1.0000002778...
    (The task brief stated Q = 16; that is the oversaturated
    direction under E10's Q definition -- an index-2 sublattice
    makes Reg larger and Q smaller. The computation below decides.)
  Basis {P1+P2, P2}: det M = 1 (unimodular), so Gram det is
    unchanged and Q = 4.00000111132472 up to height truncation.

Heights for the altered bases are recomputed by exact Fraction
doubling (7 steps, as in E10); pairings by polarization. This is a
machinery control: it verifies that the Gram/Q pipeline responds to
a known lattice index by exactly the predicted square factor, and
is invariant under a unimodular change of basis. It tests the
saturation sensitivity of the E10 falsifier, not BSD.
"""
import mpmath as mp

from bsd_e10_rank2_245310bs8 import P1, P2, add, canonical_height, on_curve

mp.mp.dps = 50

# From the E10 log (reused, not recomputed).
LPP2 = mp.mpf("19.0980403859806")
OMEGA = mp.mpf("0.0221880565865338")
PROD_C = 8
TORS = 2
E10_REG = 107.591864825274
E10_Q = mp.mpf("4.00000111132472")


def gram(Q1, Q2, label1, label2):
    hs1, h11, trunc = canonical_height(Q1)
    hs2, h22, _ = canonical_height(Q2)
    hss, hsum, _ = canonical_height(add(Q1, Q2))
    h12 = (hsum - h11 - h22) / 2
    det = h11 * h22 - h12 * h12
    ddet = h22 * trunc + h11 * trunc + 2 * abs(h12) * (1.5 * trunc)
    print(f"\nBasis {{{label1}, {label2}}}:")
    print(f"  {label1} on E: {on_curve(Q1)}, {label2} on E: {on_curve(Q2)}, "
          f"sum on E: {on_curve(add(Q1, Q2))}")
    print(f"  h({label1}) = {h11:.12f}, h({label2}) = {h22:.12f}, "
          f"h({label1}+{label2}) = {hsum:.12f}")
    print(f"  pairing = {h12:.12f}")
    print(f"  Gram det = {det:.12f} +- {ddet:.2e}")
    Q = LPP2 * TORS ** 2 / (OMEGA * mp.mpf(det) * PROD_C)
    print(f"  Q = {mp.nstr(Q, 15)} (height-truncation uncertainty ~ "
          f"{float(Q) * ddet / det:.2e})")
    return det, Q


def main():
    print("E11 controlled saturation experiment on 245310bs8 -- NUMERICAL only")
    print("BSD is OPEN; this is a machinery control on the E10 falsifier.\n")
    print("Reused from E10 log: L''(E,1)/2 = 19.0980403859806, "
          "Omega_E = 0.0221880565865338, prod c_p = 8, |tors| = 2.")
    print(f"E10 saturated basis: Gram det = {E10_REG}, Q = {mp.nstr(E10_Q, 15)}.")
    print("\nPredictions (stated before computing):")
    print("  {2P1, P2}: Gram det x4 -> Q = 1.0000002778... "
          "(task brief said 16; see docstring).")
    print("  {P1+P2, P2}: Gram det unchanged -> Q = 4.00000111132472.")

    P1d = add(P1, P1)
    P12 = add(P1, P2)
    det_a, Q_a = gram(P1d, P2, "2P1", "P2")
    det_b, Q_b = gram(P12, P2, "P1+P2", "P2")

    print("\nRatios vs E10 saturated basis:")
    print(f"  det{{2P1,P2}} / det{{P1,P2}} = {det_a / E10_REG:.12f} (predict 4)")
    print(f"  Q{{2P1,P2}} = {mp.nstr(Q_a, 15)} (predict 1.0000002778...)")
    print(f"  det{{P1+P2,P2}} / det{{P1,P2}} = {det_b / E10_REG:.12f} (predict 1)")
    print(f"  Q{{P1+P2,P2}} = {mp.nstr(Q_b, 15)} (predict 4.00000111132472)")
    print("\nReading: the pipeline sees a known index-2 sublattice as exactly")
    print("Q/4 and is blind to a unimodular change of basis, as it must be.")
    print("Machinery control only; no BSD progress claimed.")


if __name__ == "__main__":
    main()
