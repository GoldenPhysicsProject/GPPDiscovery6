# Finite Weil-positivity toy (batch 6)

Filed 2026-12-16 for Turbo audit; not banked.

`WeilPositivityToy.lean` — compiles targeted on Lean v4.35
(`lake env lean` in `~/workspace/gppverify-toolchain`, exit 0, no
warnings), no sorry/admit/native_decide/bare `import Mathlib`, headline
theorems standard-three axioms only (`propext`, `Classical.choice`,
`Quot.sound`, `#print axioms` in-file).

## What it is

Finite explicit-formula-shaped positivity: spectral poles at distinct
rates `m i` with residues `c i`, kernel `K(s) = ∑ c i * exp (-(m i) * s)`,
test weights at times `t + j*h`, Hankel Gram matrix
`G j l = K ((t + j*h) + (t + l*h))`.

Proved:
- `weilForm_eq_sum`: `xᵀ G x = ∑ i, c i * (modeSum i)^2` — one square
  per pole, weighted by residue (Weil shape).
- `gram_posSemidef_iff`: Gram PSD ⟺ every residue `c i ≥ 0`
  (no ghost/off-line-analogue contribution). Forward direction is
  Vandermonde isolation of each pole.
- `gram_posDef_iff`: Gram positive definite ⟺ every `c i > 0`.
- `gram_eq_conj`: `G = Vᵀ * diagonal c * V`,
  `V i j = exp (-(m i) * (t + j*h))`.
- `det_gram`: `det G = (∏ i, c i) * (det V)^2` — determinant audit.

## Honest scope

Finite poles, finite weights, real rates. Not the Weil form, not RH,
nothing about ζ/e_corr. The content is the certificate shape:
Gram positivity ⟺ no negative spectral residue, and the isolating
weights are the produced witnesses. Connects the ghost-pole falsifier
(OS input test) to Gram/Weil positivity language and to the
saturation determinant audit.
