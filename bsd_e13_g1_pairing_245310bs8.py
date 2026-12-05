#!/usr/bin/env python3
"""E13: G1 pairing-definition attempt on 245310bs8.

NUMERICAL / DEFINITIONAL evidence only. BSD is OPEN; nothing here is
progress on BSD.

G1 (bsd_identity_track_memo.md section 3) proposes
Phi(P) = (lambda_v(P))_v, the vector of Neron local heights, "paired
through the explicit formula", with falsifier: the Gram matrix of
Phi(P1), Phi(P2) under the candidate pairing must match the
Neron-Tate Gram matrix of Phase 11. The pairing was never defined.
This script computes the witnesses for the definition attempt:

1. The diagonal place pairing B(P,Q) = sum_v lambda_v(P) lambda_v(Q)
   (the only pairing shape the place-indexed vectors suggest without
   extra data), and the per-place products lambda_v(P1) lambda_v(P2):
   all are >= 0 with archimedean term > 0, so every diagonal pairing
   with nonnegative weights gives B(P1,P2) > 0, while the NT pairing
   is -3.70199007532019 < 0. Diagonal nonnegative pairings are killed
   by sign.

2. The placewise polarization sum_v [lambda_v(P1+P2) - lambda_v(P1)
   - lambda_v(P2)] equals the NT pairing exactly -- because it IS
   the NT pairing (hhat_BSD = 2 sum_v lambda_v, polarized). It uses
   Phi(P1+P2), not a bilinear pairing of Phi(P1) with Phi(P2), and
   no L-data / explicit-formula input enters. Circular.

3. Phi is not a homomorphism: Phi(P1+P2) - Phi(P1) - Phi(P2) is
   nonzero placewise (it is the polarization vector), and
   Phi(2P1) != 2 Phi(P1) placewise. Identity-track section 2(b)
   requires a homomorphism E(Q) x R -> H_E; local heights are
   quadratic in P, so G1's Phi fails (b) before any pairing is
   chosen.

Local heights are imported from E12 (bsd_e12_local_heights_245310bs8)
unchanged: finite places exact, archimedean Tate series tail ~1e-31.
"""
import importlib.util
import os

import mpmath as mp

mp.mp.dps = 80

_here = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location(
    "e12", os.path.join(_here, "bsd_e12_local_heights_245310bs8.py"))
e12 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(e12)


def bad_primes():
    disc = e12.discriminant()
    bad, dd, p = {}, abs(disc), 2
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
    return bad


def height_vector(P, bad):
    """Phi(P): dict place -> lambda_v(P), 'inf' for archimedean."""
    _, detail = e12.finite_local_heights(P, bad)
    vec = {p: lam for p, lam, _ in detail}
    li, _ = e12.lambda_inf(P, 50)
    vec["inf"] = li
    return vec


def places(*vecs):
    keys = set()
    for v in vecs:
        keys |= set(v)
    return sorted(keys, key=lambda k: (k == "inf", k))


def val(vec, v):
    return vec.get(v, mp.mpf(0))


def height(vec):
    return 2 * sum(vec.values())


def diag_pairing(va, vb):
    return sum(val(va, v) * val(vb, v) for v in places(va, vb))


def main():
    print("E13 G1 pairing-definition attempt on 245310bs8 -- NUMERICAL only")
    print("BSD is OPEN; this tests whether G1's pairing is defined, not BSD.\n")
    bad = bad_primes()
    P1, P2 = e12.P1, e12.P2
    P12 = e12.add(P1, P2)
    P1x2 = e12.add(P1, P1)
    vecs = {name: height_vector(P, bad) for name, P in
            [("P1", P1), ("P2", P2), ("P1+P2", P12), ("2P1", P1x2)]}
    h = {name: height(v) for name, v in vecs.items()}
    nt12 = (h["P1+P2"] - h["P1"] - h["P2"]) / 2
    print(f"hhat(P1) = {mp.nstr(h['P1'], 15)}, hhat(P2) = {mp.nstr(h['P2'], 15)}")
    print(f"NT pairing <P1,P2> = {mp.nstr(nt12, 15)} (Phase 11: -3.70199007532019)")

    print("\n-- 1. Diagonal place pairing B(P,Q) = sum_v lambda_v(P) lambda_v(Q) --")
    print("per-place products lambda_v(P1) lambda_v(P2):")
    min_prod = None
    for v in places(vecs["P1"], vecs["P2"]):
        prod = val(vecs["P1"], v) * val(vecs["P2"], v)
        min_prod = prod if min_prod is None else min(min_prod, prod)
        print(f"  v={v}: lambda(P1)={mp.nstr(val(vecs['P1'], v), 12)} "
              f"lambda(P2)={mp.nstr(val(vecs['P2'], v), 12)} "
              f"product={mp.nstr(prod, 12)}")
    b11 = diag_pairing(vecs["P1"], vecs["P1"])
    b12 = diag_pairing(vecs["P1"], vecs["P2"])
    b22 = diag_pairing(vecs["P2"], vecs["P2"])
    print(f"diagonal Gram: [[{mp.nstr(b11, 12)}, {mp.nstr(b12, 12)}], "
          f"[{mp.nstr(b12, 12)}, {mp.nstr(b22, 12)}]]")
    print(f"NT Gram:       [[{mp.nstr(h['P1'], 12)}, {mp.nstr(nt12, 12)}], "
          f"[{mp.nstr(nt12, 12)}, {mp.nstr(h['P2'], 12)}]]")
    print(f"min per-place product = {mp.nstr(min_prod, 5)} (>= 0), archimedean "
          f"product = {mp.nstr(val(vecs['P1'], 'inf') * val(vecs['P2'], 'inf'), 12)} (> 0)")
    print("=> every diagonal pairing sum_v w_v lambda_v(P1) lambda_v(P2) with")
    print("   w_v >= 0 gives B(P1,P2) >= 0; NT pairing is < 0. Sign-killed.")

    print("\n-- 2. Placewise polarization (the NT definition, circular) --")
    pol_total = mp.mpf(0)
    for v in places(vecs["P1"], vecs["P2"], vecs["P1+P2"]):
        pol = val(vecs["P1+P2"], v) - val(vecs["P1"], v) - val(vecs["P2"], v)
        pol_total += pol
        print(f"  v={v}: lambda(P1+P2)-lambda(P1)-lambda(P2) = {mp.nstr(pol, 12)}")
    print(f"sum_v polarization = {mp.nstr(pol_total, 15)}")
    print(f"NT pairing         = {mp.nstr(nt12, 15)}")
    print("=> equality is the definition hhat = 2 sum_v lambda_v polarized;")
    print("   it consumes Phi(P1+P2), is not bilinear in Phi(P1), Phi(P2),")
    print("   and no explicit-formula / L-data input enters. Circular.")

    print("\n-- 3. Phi is not a homomorphism --")
    print("Phi(P1+P2) - Phi(P1) - Phi(P2), archimedean component:")
    d_inf = val(vecs["P1+P2"], "inf") - val(vecs["P1"], "inf") - val(vecs["P2"], "inf")
    print(f"  lambda_inf(P1+P2) - lambda_inf(P1) - lambda_inf(P2) = {mp.nstr(d_inf, 12)} (!= 0)")
    print("Phi(2P1) - 2 Phi(P1), archimedean component:")
    d2_inf = val(vecs["2P1"], "inf") - 2 * val(vecs["P1"], "inf")
    print(f"  lambda_inf(2P1) = {mp.nstr(val(vecs['2P1'], 'inf'), 12)}, "
          f"2 lambda_inf(P1) = {mp.nstr(2 * val(vecs['P1'], 'inf'), 12)}, "
          f"diff = {mp.nstr(d2_inf, 12)} (!= 0)")
    b_2p1_p2 = diag_pairing(vecs["2P1"], vecs["P2"])
    print(f"diagonal pairing bilinearity check: B(2P1,P2) = {mp.nstr(b_2p1_p2, 12)}, "
          f"2 B(P1,P2) = {mp.nstr(2 * b12, 12)} (NT requires <2P1,P2> = 2<P1,P2>)")
    print("=> local heights are quadratic in P; Phi fails identity-track")
    print("   section 2(b) (homomorphism) before any pairing is chosen.")


if __name__ == "__main__":
    main()
