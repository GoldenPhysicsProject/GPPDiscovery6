# BSD saturation audit — 389a1 (numerical audit instrument)

Filed 2026-12-16 for Turbo audit (Millennium batch 3); not banked.

Demonstrates the saturation audit from `../SaturationIndex.lean` on a real
rank-2 curve: produced points spanning a sublattice of index `m` in the
Mordell–Weil lattice have height-Gram determinant exactly `m² · Reg`, and
comparing against the BSD-predicted regulator gives `m²/|Sha|` under BSD.
The determinant audits production; it does not manufacture points.

## Setup

- `E = 389a1`: `y² + y = x³ + x² − 2x`, smallest conductor rank-2 curve.
- Generators `P=(0,0)`, `Q=(1,0)` (LMFDB/Cremona; taken as given, not reproved).
- No Sage/PARI on this machine, so canonical heights are computed
  independently by Tate's limit `ĥ(R) = lim h(2ⁿR)/4ⁿ`,
  `h = log max(|num x|, den x)`, exact rational doubling
  (`fractions.Fraction`), `n ≤ 7`. Pairing by polarization.
- LMFDB values used for `L''(E,1)/2!`, `Ω`, Tamagawa product, torsion, and
  as cross-checks: https://www.lmfdb.org/EllipticCurve/Q/389/a/1
  (accessed 2026-12-15).

## Results (see `bsd_saturation.log`)

- `ĥ(P) ≈ 0.32697479` (LMFDB 0.32700077, diff −2.6e-05)
- `ĥ(Q) ≈ 0.47669440` (LMFDB 0.47671166, diff −1.7e-05)
- `⟨P,Q⟩ ≈ 0.05854291`
- computed regulator `det G ≈ 0.15243978`
  (LMFDB 0.15246018, diff −2.0e-05, relative 1.3e-04)
- BSD prediction `Reg_pred(Sha=1) = L*/(Ω·∏c_p) = 0.15246018`;
  ratio `detG/Reg_pred ≈ 0.999866`, consistent with `|Sha|=1`, saturated.
- Produced pairs: `(P,Q)`, `(P+Q,Q)` index 1 → ratio ≈ 1;
  `(P+Q,P−Q)`, `(2P,Q)`, `(P,2Q)` index 2 → ratio ≈ 4.000;
  `(3P,Q)`, `(2P+Q,P+2Q)` index 3 → ratio ≈ 9.001;
  `(2P,2Q)` index 4 → ≈ 16.002; `(3P,3Q)` index 9 → ≈ 81.011.
  `sqrt(ratio)` recovers the index to ≤ 6e-04 in all cases.

## Limitations

- Numerical evidence only. Tate-limit heights at `n=7` carry ~3e-05
  absolute error (error `O(C/4ⁿ)` with `C≈0.4` here; successive estimates
  in the log). Exact-rational doubling gets expensive fast (coordinate
  digits grow like `4ⁿ`); a local-height/sigma implementation would give
  many more digits.
- Rank, generators, `L*`, `Ω`, Tamagawa, torsion, analytic Sha are LMFDB
  data, not recomputed. In particular saturation of `P,Q` is certified
  here only modulo those inputs plus BSD for the `Sha` reading.
- This audits a known-saturated case. The interesting use is the converse:
  for produced points of unknown saturation (e.g. derived Kato classes at
  rank ≥ 2), a ratio that is a square `m²>1` quantifies exactly how much
  production is missing, and a non-square ratio falsifies the accounting.

## Reproduce

```
python3 bsd_saturation.py   # ~1 min, exact rational arithmetic
```
