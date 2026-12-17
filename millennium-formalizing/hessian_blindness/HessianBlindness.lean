import Mathlib.Tactic

/-!
# Hessian / cubic-jet blindness (finite toy)

Filed 2026-12-17 for Turbo audit (Millennium batch 7); not banked.

Two one-dimensional potentials

  `V x = x ^ 2 / 2 + x ^ 4 / 4`
  `W x = x ^ 2 / 2 - 2 * x ^ 4 + x ^ 6`

have exactly the same Taylor jet at `0` through cubic order: their
difference is `x ^ 4 * (x ^ 2 - 9 / 4)`, so value, slope, Hessian
(second derivative), and cubic coefficient at `0` all agree.

Yet their ground-state energies differ. `V ≥ 0` everywhere and `V 0 = 0`,
so `V`'s ground energy is `0`. But `W 1 = -1 / 2`, so `W`'s ground
energy is at most `-1 / 2` (and `W` is bounded below, by `-2`).

Scope label: this is the elementary shadow of the "same Hessian,
different ground states" phenomenon, in one dimension with agreement
only at a point. It does not reproduce Krieg's SO(10) result, where
agreement holds on a whole plane. Its bench use is as a calibration
toy for Gram blindness: identical local readings, different global
truth — readings audit, they do not identify.
-/

namespace HessianBlindness

/-- First potential: ground energy `0`. -/
noncomputable def V (x : ℝ) : ℝ := x ^ 2 / 2 + x ^ 4 / 4

/-- Second potential: same cubic jet at `0`, lower ground energy. -/
noncomputable def W (x : ℝ) : ℝ := x ^ 2 / 2 - 2 * x ^ 4 + x ^ 6

/-- The difference starts at fourth order: same value, slope, Hessian,
and cubic coefficient at `0`. -/
theorem jet_agreement (x : ℝ) : W x - V x = x ^ 4 * (x ^ 2 - 9 / 4) := by
  unfold V W
  ring

/-- `V` is everywhere nonnegative. -/
theorem V_nonneg (x : ℝ) : 0 ≤ V x := by
  unfold V
  positivity

/-- `V` attains `0` at the origin, so its ground energy is `0`. -/
theorem V_zero : V 0 = 0 := by
  unfold V
  norm_num

/-- `W` dips to `-1 / 2` at `x = 1`. -/
theorem W_one : W 1 = -1 / 2 := by
  unfold W
  norm_num

/-- `W` is bounded below (by `-2`), so its ground energy is a finite
number, at most `-1 / 2`. -/
theorem W_bounded_below (x : ℝ) : -2 ≤ W x := by
  unfold W
  nlinarith [sq_nonneg (x ^ 3 - x), sq_nonneg (x ^ 2 - 1), sq_nonneg x,
    sq_nonneg (x ^ 2), mul_nonneg (sq_nonneg x) (sq_nonneg (x ^ 2 - 1))]

/-- Headline: identical cubic jets at `0`, different ground energies.
`V`'s ground energy is `0`; `W` attains `-1 / 2` and never goes
below `-2`. -/
theorem same_jet_different_ground :
    (∀ x : ℝ, W x - V x = x ^ 4 * (x ^ 2 - 9 / 4)) ∧
    (∀ x : ℝ, 0 ≤ V x) ∧ V 0 = 0 ∧ W 1 = -1 / 2 ∧
    (∀ x : ℝ, -2 ≤ W x) :=
  ⟨jet_agreement, V_nonneg, V_zero, W_one, W_bounded_below⟩

end HessianBlindness

#print axioms HessianBlindness.same_jet_different_ground
