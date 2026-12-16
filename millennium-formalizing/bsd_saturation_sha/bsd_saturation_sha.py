#!/usr/bin/env python3
"""
BSD saturation audit with nontrivial Sha (local numerical scratch, not filed).

Companion to ../bsd_saturation/ (389a1, Sha = 1).  Here |Sha| > 1, so the
audit ratio for produced points of index m in the Mordell-Weil lattice is

    det Gram(produced) / Reg_pred(Sha = 1)  =  m^2 / |Sha|

under BSD, where Reg_pred(Sha = 1) = L* * |tors|^2 / (Omega * prod c_p).
Equivalently the inverse ratio is |Sha| / m^2.  A saturated production
(m = 1) therefore does NOT give ratio 1 when Sha is nontrivial; it gives
1/|Sha|, a reciprocal square.  Note the ambiguity this creates: ratio 1
can mean (m, |Sha|) = (1, 1) or (2, 4) or (3, 9), ... -- the audit alone
cannot separate missing production from Sha.

Two examples, both analytic Sha = 4 = 2^2:

1. LMFDB 571.b1 (Cremona 571b1; NOT 571a1, which is rank 2, Sha = 1 --
   the label trap in the original tasking): rank 0, so Reg = 1 by
   convention and the produced lattice is empty (det = 1).  Degenerate
   but exact-arithmetic clean.
   Data: LMFDB ec_mwbsd record, accessed 2026-12-16,
   https://www.lmfdb.org/EllipticCurve/Q/data/571.b1

2. LMFDB 154560.ga1 (Cremona 154560bp5): rank 1, generator
   P = (69146, 11385), torsion Z/2.  Canonical height of P recomputed
   independently by Tate's limit with exact rational doubling; L*, Omega,
   Tamagawa product, torsion, rank/generator status are LMFDB data.
   https://www.lmfdb.org/EllipticCurve/Q/154560/ga/1 (accessed 2026-12-16)

Numerical evidence only.  Nothing here proves BSD, finiteness of Sha, or
saturation; rank/generator/Sha inputs are database values, labelled as such.
"""

from fractions import Fraction
import math

# ---------------------------------------------------------------- 571.b1
# ainvs [0,-1,1,-929,-10595]: y^2 + y = x^3 - x^2 - 929x - 10595
E571 = dict(
    label="571.b1 (Cremona 571b1)",
    rank=0,
    reg=1.0,                      # rank 0 convention
    omega=0.43234125627186097023531760110,
    special=1.7293650250874438809412704044174030293,   # L(E,1)
    tamagawa=1,
    torsion=1,
    sha_an_lmfdb=4.0,
)

# ------------------------------------------------------------ 154560.ga1
# ainvs [0,1,0,-14333276161,660485328353279]:
#   y^2 = x^3 + x^2 - 14333276161 x + 660485328353279
A2, A4, A6 = 1, -14333276161, 660485328353279
P_GEN = (Fraction(69146), Fraction(11385))     # LMFDB generator, infinite order
P_TOR = (Fraction(69121), Fraction(0))         # LMFDB torsion point, order 2

E154560 = dict(
    label="154560.ga1 (Cremona 154560bp5)",
    rank=1,
    reg_lmfdb=2.6468129498430081443754999602,   # = hhat(P) per LMFDB
    omega=0.11362461906671824709295794102,
    special=9.6237796213365961796809563711,     # L'(E,1)
    tamagawa=32,
    torsion=2,
    sha_an_lmfdb=4.0,                            # LMFDB: approx 4 = 2^2 (rounded)
)


def on_curve(P):
    x, y = P
    return y * y == x**3 + A2 * x * x + A4 * x + A6


def double(P):
    """Doubling on y^2 = x^3 + A2 x^2 + A4 x + A6 (a1 = a3 = 0)."""
    x, y = P
    lam = (3 * x * x + 2 * A2 * x + A4) / (2 * y)
    x3 = lam * lam - A2 - 2 * x
    y3 = lam * (x - x3) - y
    return (x3, y3)


def log_abs_int(n):
    """log|n| for huge ints via top bits (relative error ~2^-53)."""
    n = abs(n)
    bits = n.bit_length()
    if bits <= 53:
        return math.log(n)
    shift = bits - 53
    return shift * math.log(2.0) + math.log(n >> shift)


def tate_height(P, n_max=7):
    """hhat(P) = lim h(2^n P)/4^n, h = log max(|num x|, den x)."""
    estimates = []
    R = P
    for n in range(n_max + 1):
        x = R[0]
        h = max(log_abs_int(x.numerator), log_abs_int(x.denominator))
        estimates.append(h / 4**n)
        R = double(R)
    return estimates


def audit(name, special, omega, reg, tamagawa, torsion):
    """Return (analytic Sha, Reg_pred(Sha=1), saturated ratio det/Reg_pred)."""
    sha_an = special * torsion**2 / (omega * reg * tamagawa)
    reg_pred_sha1 = special * torsion**2 / (omega * tamagawa)
    ratio = reg / reg_pred_sha1          # m = 1: should be 1/|Sha|
    print(f"[{name}]")
    print(f"  L*                    = {special:.16g}")
    print(f"  Omega                 = {omega:.16g}")
    print(f"  Reg (produced, m=1)   = {reg:.16g}")
    print(f"  prod c_p = {tamagawa}, |tors| = {torsion}")
    print(f"  analytic Sha = L*|tors|^2/(Omega*Reg*prod c) = {sha_an:.12f}")
    print(f"  Reg_pred(Sha=1)       = {reg_pred_sha1:.16g}")
    print(f"  ratio det/Reg_pred    = {ratio:.12f}   (expect 1/|Sha| = 0.25)")
    print(f"  inverse ratio         = {1.0/ratio:.12f}   (expect |Sha| = 4 = 2^2)")
    print(f"  sqrt(inverse ratio)   = {math.sqrt(1.0/ratio):.12f}   (expect 2)")
    return sha_an, reg_pred_sha1, ratio


def main():
    print("BSD saturation audit, nontrivial Sha (numerical only, not filed)")
    print("ratio for index-m production = m^2/|Sha| under BSD\n")

    # ---- example 1: rank 0, degenerate but clean
    e = E571
    audit(e["label"] + ", rank 0, Reg=1 (empty Gram det)",
          e["special"], e["omega"], e["reg"], e["tamagawa"], e["torsion"])
    print(f"  LMFDB sha_an          = {e['sha_an_lmfdb']} (exact in database)")
    print("  NOTE label trap: Cremona 571a1 is a different curve")
    print("       (y^2+y=x^3+x^2-4x+2, rank 2, Sha=1).  Sha=4 is 571.b1.\n")

    # ---- example 2: rank 1, independent height
    assert on_curve(P_GEN), "generator not on curve"
    assert on_curve(P_TOR), "torsion point not on curve"
    print("[154560.ga1] point checks: P=(69146,11385) and (69121,0) on curve: OK")
    est = tate_height(P_GEN, n_max=7)
    for n, v in enumerate(est):
        print(f"  Tate height estimate n={n}: {v:.12f}")
    hhat = est[-1]
    reg_lmfdb = E154560["reg_lmfdb"]
    print(f"  hhat(P) Tate n=7      = {hhat:.12f}")
    print(f"  hhat(P) LMFDB         = {reg_lmfdb:.12f}")
    print(f"  diff                  = {hhat - reg_lmfdb:+.3e} "
          f"(rel {abs(hhat-reg_lmfdb)/reg_lmfdb:.3e})\n")

    e = E154560
    print("Using LMFDB regulator:")
    audit(e["label"] + ", rank 1", e["special"], e["omega"],
          reg_lmfdb, e["tamagawa"], e["torsion"])
    print("\nUsing independently computed Tate height as regulator:")
    audit(e["label"] + ", rank 1 (Tate height)", e["special"], e["omega"],
          hhat, e["tamagawa"], e["torsion"])

    # ---- index table: the m^2/|Sha| ambiguity
    print("\nIndex table for |Sha| = 4 (ratio = m^2/4):")
    for m in range(1, 7):
        print(f"  m={m}: ratio = {m*m/4:.4f}"
              + ("   <-- ratio 1, indistinguishable from (m,|Sha|)=(1,1)"
                 if m == 2 else ""))
    print("\nConclusion: saturated production with |Sha|=4 gives ratio 1/4,")
    print("a reciprocal square.  The audit measures m^2/|Sha|, never m alone;")
    print("separating missing production from Sha needs independent input")
    print("(descent / Selmer bounds), exactly as in the rank>=2 programme.")


if __name__ == "__main__":
    main()
