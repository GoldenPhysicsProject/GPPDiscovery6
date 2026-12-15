# Navier–Stokes scaling criticality — obstruction skeleton

Filed 2026-12-15 (Millennium batch 2) for Turbo audit; not banked.
Not progress
on regularity or blow-up: this machine-checks *why* the known a
priori estimate is supercritical.

## What is proved (`NavierStokesScaling.lean`)

Compiled targeted with `lake env lean` in `~/workspace/gppverify-toolchain`
(Lean v4.35.0), no sorry, no warnings. Headline theorems depend only
on `propext`, `Classical.choice`, `Quot.sound` (printed in-file).

Fields are arbitrary maps `EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)`
at a fixed time slice; no regularity or divergence-free condition.
`lpQuantity p u = (∫ ‖u‖^p)^{1/p}` with the Bochner convention
(integral = 0 if not integrable); scaling identities hold regardless
via Mathlib's `Measure.integral_comp_smul`.

- `powIntegral_amplitude_rescale`: `∫ ‖a • u(λ • x)‖^p = a^p λ^{-3} ∫ ‖u‖^p`
  for `a, λ > 0` — the `λ^{-3}` is the 3D Jacobian.
- `lpQuantity_rescale`: under NS rescaling `u_λ(x) = λ • u(λ • x)`,
  `‖u_λ‖_{L^p} = λ^{1 - 3/p} ‖u‖_{L^p}`.
- `lpQuantity_two_rescale`: energy norm scales `λ^{-1/2}`.
- `lpQuantity_three_rescale`: `L³` invariant (scaling-critical).
- `critical_exponent_unique`: `p = 3` is the unique critical exponent.
- `lpQuantity_two_rescale_tendsto_zero`: rescaled energy quantity → 0
  as `λ → ∞` for any fixed field — supercriticality as a limit:
  energy control degenerates at small scales.
- `gradientQuantity_rescale`: gradient quantity `(∫ ‖λ² • w(λ • x)‖²)^{1/2}`
  scales `λ^{1/2}`, where abstract field `w` stands for `∇u` and the
  `λ²` amplitude (amplitude × chain rule) is modelled, not derived.
- `hdotHalf_geometric_mean_invariant`: geometric mean of `L²` and
  gradient quantities is invariant — the exponent arithmetic behind
  `Ḣ^{1/2}` criticality. The interpolation inequality itself is
  NOT formalized.
- Enstrophy ODE: `enstrophySolution t = (1 - 2t)^{-1/2}` satisfies
  `y' = y³`, `y(0) = 1` for `t < 1/2`
  (`enstrophySolution_hasDerivAt`), blows up as `t → 1/2⁻`
  (`enstrophySolution_tendsto_atTop`), and exceeds any bound before
  `t = 1/2` (`enstrophy_no_global_bound`). So an enstrophy-type
  differential inequality `Y' ≤ C Y³` permits finite-time blow-up
  and yields no global bound by itself. General `C, y₀ > 0` reduce
  to the normalized case by rescaling `Y` and time (blow-up time
  `1/(2C y₀²)`); that reduction is not formalized, and no comparison
  principle for `Y' ≤ C Y³` is proved — only that the equality case
  already blows up, so the inequality cannot exclude it.

## Gaps vs full Navier–Stokes

- No PDE: Mathlib has no NS operator, no Leray–Hopf weak solutions,
  no energy inequality, no pressure/divergence-free projection.
  The `λ²` time scaling and PDE invariance under rescaling are
  stated in comments only.
- No Sobolev spaces: `Ḣ^{1/2}` appears only as interpolation
  exponent arithmetic; no `Ḣ^{1/2} ↪ L³` embedding, no fractional
  Laplacian, no chain rule for `∇u_λ` (amplitude modelled).
- No vortex stretching term, no enstrophy identity — the ODE is the
  schematic scalar inequality after absorbing dissipation, not
  derived from the PDE.
- `lpQuantity` is not Mathlib's `Lp` norm (no a.e. quotient, no
  integrability hypothesis); identifying the two for `u ∈ L^p`
  is not done.

Next formalizable steps, in order: (1) identify `lpQuantity` with
`‖·‖` in `Lp` for integrable fields; (2) general-`C` enstrophy
comparison lemma (`Y' ≤ C Y³`, `Y > 0` ⇒ `Y(t)^{-2} ≥ Y(0)^{-2} - 2Ct`
while defined); (3) Sobolev embedding infrastructure (large).
