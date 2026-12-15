import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Navier–Stokes scaling criticality (obstruction skeleton)

Filed 2026-12-15 (Millennium batch 2) for Turbo audit; not banked.

What is formalized here, honestly:

* The Navier–Stokes rescaling `u_λ(x) = λ • u(λ • x)` on `ℝ³`
  (modelled as `EuclideanSpace ℝ (Fin 3)`), at a fixed time slice.
* Exact scaling of the `L^p` quantity `(∫ ‖u‖^p)^{1/p}`:
  it picks up `λ^{1 - 3/p}`. In particular
  - `p = 2` (energy norm): scales as `λ^{-1/2}` — as `λ → ∞`
    (zooming into small scales) the energy norm of the rescaled field
    *shrinks*, i.e. energy control becomes weaker at small scales:
    3D Navier–Stokes is energy-supercritical;
  - `p = 3`: invariant — `L³` is scaling-critical.
* `Ḣ^{1/2}` criticality via interpolation exponents: the gradient
  quantity `(∫ ‖∇u‖²)^{1/2}` scales as `λ^{1/2}` (amplitude `λ²`
  for the rescaled gradient, modelled here by an abstract field `w`
  standing for `∇u`), so the geometric mean of the `L²` quantity
  (`λ^{-1/2}`) and the gradient quantity (`λ^{1/2}`) is invariant.
  This is the exponent arithmetic behind `Ḣ^{1/2}` being critical;
  the interpolation inequality itself is NOT formalized.
* The enstrophy differential inequality `Y' ≤ C Y³` cannot by itself
  give a global bound: the equality case `y' = y³`, `y(0) = 1` has the
  explicit solution `y(t) = (1 - 2t)^{-1/2}`, which blows up at
  `t = 1/2`. So an estimate of enstrophy type *permits* finite-time
  blow-up; it neither proves blow-up nor excludes it. (General
  `C, y₀ > 0` reduce to the normalized case by rescaling time and
  amplitude; that reduction is stated in the README, not formalized.)

What is NOT here (see README.md): the Navier–Stokes PDE itself
(Mathlib has no NS operator, no Leray–Hopf theory, no Sobolev
embedding `Ḣ^{1/2} ↪ L³`), divergence-free condition, pressure,
vortex stretching, existence/uniqueness/regularity. This file is the
scaling bookkeeping that explains *why* the known a priori estimate
is supercritical — the obstruction, machine-checked — not progress
on regularity or blow-up.
-/

open MeasureTheory Real Filter Topology

noncomputable section

namespace NavierStokesScaling

/-- Physical space `ℝ³`. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- A velocity field at a fixed time slice. No regularity, no
divergence-free condition: scaling bookkeeping needs neither. -/
abbrev Field := Space3 → Space3

/-- Navier–Stokes rescaling at a fixed time slice:
`u_λ(x) = λ • u(λ • x)`. (The full space-time rescaling is
`u_λ(x, t) = λ u(λ x, λ² t)`; the `λ²` time scaling is what makes
this the symmetry of the PDE, but the PDE is not formalized here.) -/
def rescale (lam : ℝ) (u : Field) : Field :=
  fun x => lam • u (lam • x)

/-- The `p`-th power integral `∫ ‖u x‖^p dx` (Lebesgue measure).
Bochner integral convention: `0` if not integrable; the scaling
identity below holds regardless, by `Measure.integral_comp_smul`. -/
def powIntegral (p : ℝ) (u : Field) : ℝ :=
  ∫ x, ‖u x‖ ^ p

/-- The `L^p` quantity `(∫ ‖u‖^p)^{1/p}`. For `u` in `L^p` this is
the `L^p` norm; here it is defined for every field, with the Bochner
convention above. -/
def lpQuantity (p : ℝ) (u : Field) : ℝ :=
  (powIntegral p u) ^ (p⁻¹)

theorem powIntegral_nonneg (p : ℝ) (u : Field) : 0 ≤ powIntegral p u :=
  integral_nonneg_of_ae (ae_of_all _ fun _x => Real.rpow_nonneg (norm_nonneg _) _)

theorem lpQuantity_nonneg (p : ℝ) (u : Field) : 0 ≤ lpQuantity p u :=
  Real.rpow_nonneg (powIntegral_nonneg p u) _

/-- Core scaling identity: amplitude `a`, spatial dilation `λ`:
`∫ ‖a • u(λ • x)‖^p dx = a^p λ^{-3} ∫ ‖u‖^p dx` for `a, λ > 0`.
The `λ^{-3}` is the Jacobian in dimension 3. -/
theorem powIntegral_amplitude_rescale {a lam p : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (u : Field) :
    (∫ x, ‖a • u (lam • x)‖ ^ p) = a ^ p * lam ^ (-3 : ℝ) * powIntegral p u := by
  have h1 : (∫ x, ‖a • u (lam • x)‖ ^ p)
      = a ^ p * ∫ x, ‖u (lam • x)‖ ^ p := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with _x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, Real.mul_rpow ha.le (norm_nonneg _)]
  have h2 : (∫ x, ‖u (lam • x)‖ ^ p)
      = lam ^ (-3 : ℝ) * powIntegral p u := by
    have h := Measure.integral_comp_smul (μ := (volume : Measure Space3))
      (fun y => ‖u y‖ ^ p) lam
    rw [finrank_euclideanSpace_fin] at h
    rw [h]
    simp only [smul_eq_mul]
    rw [abs_of_pos (by positivity : (0:ℝ) < (lam ^ 3)⁻¹)]
    rw [← Real.rpow_natCast lam 3, ← Real.rpow_neg hlam.le]
    ring_nf
    rfl
  rw [h1, h2]
  ring

/-- `L^p` quantity scaling under Navier–Stokes rescaling:
`‖u_λ‖_{L^p} = λ^{1 - 3/p} ‖u‖_{L^p}` for `λ > 0`, `p > 0`. -/
theorem lpQuantity_rescale {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p) (u : Field) :
    lpQuantity p (rescale lam u) = lam ^ (1 - 3 / p) * lpQuantity p u := by
  unfold lpQuantity
  have hrescale : powIntegral p (rescale lam u)
      = ∫ x, ‖lam • u (lam • x)‖ ^ p := rfl
  rw [hrescale, powIntegral_amplitude_rescale hlam hlam u]
  rw [Real.mul_rpow (by positivity) (powIntegral_nonneg p u)]
  congr 1
  rw [← Real.rpow_add hlam, ← Real.rpow_mul hlam.le]
  congr 1
  field_simp
  ring

/-- Energy norm scaling: `‖u_λ‖_{L²} = λ^{-1/2} ‖u‖_{L²}`.
Zooming in (`λ → ∞`) shrinks the rescaled energy norm: energy
control degenerates at small scales. This is supercriticality. -/
theorem lpQuantity_two_rescale {lam : ℝ} (hlam : 0 < lam) (u : Field) :
    lpQuantity 2 (rescale lam u) = lam ^ (-(1/2) : ℝ) * lpQuantity 2 u := by
  rw [lpQuantity_rescale hlam (by norm_num) u]
  norm_num

/-- `L³` is scaling-critical: invariant under Navier–Stokes rescaling. -/
theorem lpQuantity_three_rescale {lam : ℝ} (hlam : 0 < lam) (u : Field) :
    lpQuantity 3 (rescale lam u) = lpQuantity 3 u := by
  rw [lpQuantity_rescale hlam (by norm_num) u]
  norm_num

/-- `p = 3` is the *unique* critical exponent: `1 - 3/p = 0 ↔ p = 3`
for `p > 0`. Every `p < 3` quantity shrinks under zoom-in,
every `p > 3` quantity grows. -/
theorem critical_exponent_unique {p : ℝ} (hp : 0 < p) :
    (1 - 3 / p = 0) ↔ p = 3 := by
  constructor
  · intro h
    have : 3 / p = 1 := by linarith
    field_simp at this
    linarith
  · intro h
    rw [h]
    norm_num

/-- Supercriticality, stated as a limit: for a fixed field with finite
`L²` quantity, the rescaled energy quantity tends to `0` as
`λ → ∞`. Arbitrarily violent small-scale behaviour is compatible
with arbitrarily small rescaled energy — the energy inequality
cannot see the critical norm. -/
theorem lpQuantity_two_rescale_tendsto_zero (u : Field) :
    Tendsto (fun lam => lpQuantity 2 (rescale lam u)) atTop (𝓝 0) := by
  have h : (fun lam => lpQuantity 2 (rescale lam u))
      =ᶠ[atTop] fun lam => lam ^ (-(1/2) : ℝ) * lpQuantity 2 u := by
    filter_upwards [eventually_gt_atTop 0] with lam hlam
    exact lpQuantity_two_rescale hlam u
  apply Tendsto.congr' h.symm
  have hpow : Tendsto (fun lam : ℝ => lam ^ (-(1/2) : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)
  simpa using hpow.mul_const _

/-- Gradient quantity scaling: if `w` stands for `∇u`, the rescaled
gradient is `λ² • w(λ • x)` (one `λ` from amplitude, one from the
chain rule), so `(∫ ‖∇u_λ‖²)^{1/2} = λ^{1/2} (∫ ‖w‖²)^{1/2}`.
The chain-rule step is modelled, not proved: `w` is an abstract
field and the rescaled gradient is *defined* with amplitude `λ²`. -/
theorem gradientQuantity_rescale {lam : ℝ} (hlam : 0 < lam) (w : Field) :
    (∫ x, ‖(lam ^ 2) • w (lam • x)‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹)
      = lam ^ (1/2 : ℝ) * (powIntegral 2 w) ^ ((2 : ℝ)⁻¹) := by
  rw [powIntegral_amplitude_rescale (by positivity) hlam w]
  rw [Real.mul_rpow (by positivity) (powIntegral_nonneg 2 w)]
  congr 1
  have hfactor : ((lam ^ 2) ^ (2 : ℝ) * lam ^ (-3 : ℝ)) = lam ^ (1 : ℝ) := by
    rw [← Real.rpow_natCast lam 2, ← Real.rpow_mul hlam.le,
      ← Real.rpow_add hlam]
    norm_num
  rw [hfactor, ← Real.rpow_mul hlam.le]
  norm_num

/-- `Ḣ^{1/2}` criticality as exponent arithmetic: the geometric mean
of the `L²` quantity (scaling `λ^{-1/2}`) and the gradient quantity
(scaling `λ^{1/2}`) is invariant. This is the scaling shadow of the
interpolation `‖u‖_{Ḣ^{1/2}} ≲ ‖u‖_{L²}^{1/2} ‖∇u‖_{L²}^{1/2}`;
the interpolation inequality itself is not formalized. -/
theorem hdotHalf_geometric_mean_invariant {lam : ℝ} (hlam : 0 < lam)
    (u w : Field) :
    (lpQuantity 2 (rescale lam u)) ^ (1/2 : ℝ)
        * ((∫ x, ‖(lam ^ 2) • w (lam • x)‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹)) ^ (1/2 : ℝ)
      = (lpQuantity 2 u) ^ (1/2 : ℝ)
        * ((powIntegral 2 w) ^ ((2 : ℝ)⁻¹)) ^ (1/2 : ℝ) := by
  rw [lpQuantity_two_rescale hlam u, gradientQuantity_rescale hlam w]
  rw [Real.mul_rpow (Real.rpow_nonneg hlam.le _) (lpQuantity_nonneg 2 u),
    Real.mul_rpow (Real.rpow_nonneg hlam.le _)
        (Real.rpow_nonneg (powIntegral_nonneg 2 w) _)]
  have hcancel : (lam ^ (-(1/2) : ℝ)) ^ (1/2 : ℝ)
      * (lam ^ (1/2 : ℝ)) ^ (1/2 : ℝ) = 1 := by
    rw [← Real.rpow_mul hlam.le, ← Real.rpow_mul hlam.le,
      ← Real.rpow_add hlam]
    norm_num
  calc (lam ^ (-(1/2) : ℝ)) ^ (1/2 : ℝ) * (lpQuantity 2 u) ^ (1/2 : ℝ)
        * ((lam ^ (1/2 : ℝ)) ^ (1/2 : ℝ)
          * ((powIntegral 2 w) ^ ((2 : ℝ)⁻¹)) ^ (1/2 : ℝ))
      = ((lam ^ (-(1/2) : ℝ)) ^ (1/2 : ℝ)
          * (lam ^ (1/2 : ℝ)) ^ (1/2 : ℝ))
        * ((lpQuantity 2 u) ^ (1/2 : ℝ)
          * ((powIntegral 2 w) ^ ((2 : ℝ)⁻¹)) ^ (1/2 : ℝ)) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-! ## Enstrophy inequality permits blow-up

The standard enstrophy estimate gives, schematically,
`Y' ≤ C Y³` for `Y = ‖∇u‖₂²` after absorbing dissipation.
The equality case already blows up in finite time, so this
inequality alone can never yield a global bound. -/

/-- Explicit equality-case solution of `y' = y³`, `y(0) = 1`:
`y(t) = (1 - 2t)^{-1/2}`, defined (as a real rpow) for all `t`,
genuine solution for `t < 1/2`. -/
def enstrophySolution (t : ℝ) : ℝ := (1 - 2 * t) ^ (-(1/2) : ℝ)

theorem enstrophySolution_zero : enstrophySolution 0 = 1 := by
  simp [enstrophySolution]

/-- The explicit solution satisfies `y' = y³` on `t < 1/2`. -/
theorem enstrophySolution_hasDerivAt {t : ℝ} (ht : t < 1 / 2) :
    HasDerivAt enstrophySolution ((enstrophySolution t) ^ 3) t := by
  have hpos : (0 : ℝ) < 1 - 2 * t := by linarith
  have hbase : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
  have h := hbase.rpow_const (p := (-(1/2) : ℝ)) (Or.inl (ne_of_gt hpos))
  -- h : HasDerivAt (fun s => (1 - 2s)^(-1/2)) ((-1/2) * (1-2t)^(-1/2-1) * (-2)) t
  have hderiv_eq : (enstrophySolution t) ^ 3
      = -2 * (-(1/2) : ℝ) * (1 - 2 * t) ^ (-(1/2) - 1 : ℝ) := by
    unfold enstrophySolution
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos.le]
    norm_num
  rw [hderiv_eq]
  exact h

/-- The explicit solution blows up as `t → 1/2` from below:
`y(t) → ∞`. Hence the differential inequality `Y' ≤ Y³`
(normalized enstrophy type) is compatible with finite-time
blow-up and yields no global a priori bound by itself. -/
theorem enstrophySolution_tendsto_atTop :
    Tendsto enstrophySolution (𝓝[<] (1 / 2)) atTop := by
  unfold enstrophySolution
  have h1 : Tendsto (fun t : ℝ => 1 - 2 * t) (𝓝[<] (1 / 2)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : Continuous fun t : ℝ => 1 - 2 * t := by continuity
      have hlim := hcont.tendsto (1 / 2)
      norm_num at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_Iio] at ht
      simp only [Set.mem_Ioi]
      linarith
  exact (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-(1/2) : ℝ) < 0)).comp h1

/-- No global bound from the enstrophy inequality alone: for every
`M`, the equality-case solution exceeds `M` at some time `t < 1/2`,
while satisfying `y' = y³` (hence `y' ≤ y³`) on `[0, t]`. -/
theorem enstrophy_no_global_bound (M : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 / 2 ∧ M < enstrophySolution t := by
  obtain ⟨t, htM, ht⟩ :=
    ((enstrophySolution_tendsto_atTop.eventually_gt_atTop M).and
      self_mem_nhdsWithin).exists
  rcases le_or_gt 0 t with ht0 | ht0
  · exact ⟨t, ht0, ht, htM⟩
  · -- t < 0, so y(t) ≤ 1 = y(0); use t = 0 instead.
    refine ⟨0, le_rfl, by norm_num, ?_⟩
    rw [enstrophySolution_zero]
    have hle : enstrophySolution t ≤ 1 := by
      unfold enstrophySolution
      have hbase : (1 : ℝ) ≤ 1 - 2 * t := by linarith
      calc (1 - 2 * t) ^ (-(1/2) : ℝ) ≤ (1 : ℝ) ^ (-(1/2) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hbase (by norm_num)
        _ = 1 := Real.one_rpow _
    linarith

#print axioms lpQuantity_rescale
#print axioms lpQuantity_two_rescale_tendsto_zero
#print axioms hdotHalf_geometric_mean_invariant
#print axioms enstrophySolution_hasDerivAt
#print axioms enstrophy_no_global_bound

end NavierStokesScaling

end
