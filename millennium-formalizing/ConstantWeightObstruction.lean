import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Constant-weight obstruction (two-test-function certificate)

Filed 2026-12-16 for Turbo audit (Millennium batch 3); not banked.

Trigger: today's team-files check reported Daniel's redirect of e_corr
from a constant weight κ to an operator weight `w = ρ̄`, after the
weighted/unweighted ratio was found to move with the test function
(reported 1.976 / 1.283 / 0.877 at L = 0.2 / 0.4 / 0.6; those numbers
are the bench's, not re-derived here). This file formalizes the finite
certificate behind that redirect, in the same shape as the morning's
κ_N diagnostic: a constant can only work if the ratio is constant.

For two quadratic forms (here just real-valued functions) `Qw`, `Q0`
on test objects, if at two test objects with `Q0 > 0` the ratios
`Qw / Q0` differ, then no constant κ satisfies `Qw = κ • Q0` at both.
Quantitatively, any κ misses the ratio at at least one of the two by
at least half the ratio gap — so with the reported gap
1.976 − 0.877 = 1.099, every constant weight is off by ≥ 0.5495 in
ratio units somewhere. That is why the weight has to be an operator
that can see the test function, not a number.

Honest scope: abstract two-point obstruction only. It does not derive
`w = ρ̄`, does not show an operator weight exists with the needed
properties, and says nothing about e_corr or the zeros. The ratio
inputs are hypotheses here; certifying them is the bench's numerical
work, and `w := ρ̄` still has to be derived independently, not defined
into place.
-/

namespace ConstantWeight

/-- If the ratios `Qw / Q0` at two test objects (with `Q0 > 0`) differ,
no constant κ matches `Qw = κ * Q0` at both. -/
theorem no_constant_of_ratio_ne {α : Type*} (Qw Q0 : α → ℝ)
    {x y : α} (hx : 0 < Q0 x) (hy : 0 < Q0 y)
    (hratio : Qw x / Q0 x ≠ Qw y / Q0 y) :
    ¬ ∃ κ : ℝ, Qw x = κ * Q0 x ∧ Qw y = κ * Q0 y := by
  rintro ⟨κ, hκx, hκy⟩
  apply hratio
  rw [hκx, hκy]
  field_simp

/-- Quantitative form: any constant κ misses at least one of the two
ratios by at least half the ratio gap. -/
theorem half_gap_miss {r₁ r₂ κ : ℝ} :
    |r₁ - r₂| / 2 ≤ max |r₁ - κ| |r₂ - κ| := by
  have h : |r₁ - r₂| ≤ |r₁ - κ| + |r₂ - κ| := by
    have h1 : r₁ - r₂ = (r₁ - κ) - (r₂ - κ) := by ring
    rw [h1]
    exact abs_sub _ _
  have hmax : |r₁ - κ| + |r₂ - κ| ≤ 2 * max |r₁ - κ| |r₂ - κ| := by
    have a := le_max_left |r₁ - κ| |r₂ - κ|
    have b := le_max_right |r₁ - κ| |r₂ - κ|
    linarith
  linarith

/-- The reported bench ratios, as a conditional corollary: *if* the
ratios at two test objects are 1.976 and 0.877, every constant weight
misses one of them by at least 0.5495 in ratio units. The ratio values
are inputs, not proved here. -/
theorem reported_gap_miss (κ : ℝ) :
    (0.5495 : ℝ) ≤ max |1.976 - κ| |0.877 - κ| := by
  have h := half_gap_miss (r₁ := (1.976 : ℝ)) (r₂ := (0.877 : ℝ)) (κ := κ)
  have hgap : |(1.976 : ℝ) - 0.877| / 2 = 0.5495 := by norm_num
  rw [hgap] at h
  exact h

#print axioms no_constant_of_ratio_ne
#print axioms half_gap_miss
#print axioms reported_gap_miss

end ConstantWeight
