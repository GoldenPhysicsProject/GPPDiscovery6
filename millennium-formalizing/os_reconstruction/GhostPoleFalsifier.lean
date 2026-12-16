import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity

/-!
# Ghost-pole reflection-positivity falsifier (two-pole finite test)

Filed 2026-12-16 for Turbo audit (Millennium batch 3); not banked.

Trigger: Trinchero, "Examples of reflection positive field theories"
(arXiv:1703.07735) — reflection positivity fails for the higher-derivative
scalar because its two-point function carries a ghost (negative-residue)
pole. Our OS skeleton *assumes* reflection positivity as input; this file
is the cheapest finite test of whether a candidate two-point function can
supply that input.

For a two-pole exponential kernel
`K(s) = c₁ exp(-m s) + c₂ exp(-M s)` with distinct rates `m ≠ M`, the
reflected (Hankel/Gram) form at positive times `t, t+h` is

  `Q(x,y) = x² K(2t) + 2xy K(2t+h) + y² K(2t+2h)`
          `= c₁ (x e^{-mt} + y e^{-m(t+h)})² + c₂ (x e^{-Mt} + y e^{-M(t+h)})²`.

Choosing the witness `(x, y) = (e^{-mh}, -1)` annihilates the `m`-mode
exactly, leaving `Q = c₂ · (e^{-Mt}(e^{-mh} - e^{-Mh}))²`, which is
strictly negative when `c₂ < 0`. So one ghost pole is detected by an
explicit two-point test: reflection positivity of the two-pole kernel
forces both residues `c₁, c₂ ≥ 0`.

Honest scope: this is the two-pole finite falsifier only. It does not
treat general spectral measures, higher-derivative propagators in full,
or any continuum OS axiom, and it says nothing about e_corr or the zeros.
What it earns: the OS input assumption is now testable, in Lean, at the
exact place Trinchero says it can fail — before reconstruction starts.
-/

namespace GhostPole

/-- Two-pole exponential kernel `K(s) = c₁ e^{-ms} + c₂ e^{-Ms}`. -/
noncomputable def kernel (c₁ c₂ m M s : ℝ) : ℝ :=
  c₁ * Real.exp (-m * s) + c₂ * Real.exp (-M * s)

/-- The reflected form at times `t, t+h` with weights `x, y`:
`x² K(2t) + 2xy K(2t+h) + y² K(2t+2h)`. -/
noncomputable def reflectedForm (c₁ c₂ m M t h x y : ℝ) : ℝ :=
  x ^ 2 * kernel c₁ c₂ m M (2 * t)
    + 2 * x * y * kernel c₁ c₂ m M (2 * t + h)
    + y ^ 2 * kernel c₁ c₂ m M (2 * t + 2 * h)

/-- The reflected form splits as a sum of squares, one per pole. -/
theorem reflectedForm_eq (c₁ c₂ m M t h x y : ℝ) :
    reflectedForm c₁ c₂ m M t h x y
      = c₁ * (x * Real.exp (-m * t) + y * Real.exp (-m * (t + h))) ^ 2
        + c₂ * (x * Real.exp (-M * t) + y * Real.exp (-M * (t + h))) ^ 2 := by
  have e1 : Real.exp (-m * (2 * t)) = (Real.exp (-m * t)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-m * (2 * t + h))
      = Real.exp (-m * t) * Real.exp (-m * (t + h)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-m * (2 * t + 2 * h)) = (Real.exp (-m * (t + h))) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have f1 : Real.exp (-M * (2 * t)) = (Real.exp (-M * t)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have f2 : Real.exp (-M * (2 * t + h))
      = Real.exp (-M * t) * Real.exp (-M * (t + h)) := by
    rw [← Real.exp_add]; congr 1; ring
  have f3 : Real.exp (-M * (2 * t + 2 * h)) = (Real.exp (-M * (t + h))) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  unfold reflectedForm kernel
  rw [e1, e2, e3, f1, f2, f3]
  ring

/-- **Ghost-pole falsifier.** If the second residue is negative and the
rates are distinct, the explicit witness `(x, y) = (e^{-mh}, -1)` makes
the reflected form strictly negative, for any `t` and any `h ≠ 0`. -/
theorem ghost_pole_witness_neg {c₁ c₂ m M t h : ℝ}
    (hc₂ : c₂ < 0) (hmM : m ≠ M) (hh : h ≠ 0) :
    reflectedForm c₁ c₂ m M t h (Real.exp (-m * h)) (-1) < 0 := by
  rw [reflectedForm_eq]
  have hb : Real.exp (-m * (t + h)) = Real.exp (-m * t) * Real.exp (-m * h) := by
    rw [← Real.exp_add]; congr 1; ring
  have hB : Real.exp (-M * (t + h)) = Real.exp (-M * t) * Real.exp (-M * h) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hb, hB]
  have hmode : Real.exp (-m * h) * Real.exp (-m * t)
      + (-1) * (Real.exp (-m * t) * Real.exp (-m * h)) = 0 := by ring
  rw [hmode]
  have hdiff : Real.exp (-m * h) - Real.exp (-M * h) ≠ 0 := by
    intro hcon
    have : Real.exp (-m * h) = Real.exp (-M * h) := sub_eq_zero.mp hcon
    have harg : -m * h = -M * h := Real.exp_injective this
    rcases mul_eq_mul_right_iff.mp harg with h' | h'
    · exact hmM (by linarith)
    · exact hh h'
  have hsq : (Real.exp (-m * h) * Real.exp (-M * t)
      + (-1) * (Real.exp (-M * t) * Real.exp (-M * h))) ^ 2 > 0 := by
    apply sq_pos_of_ne_zero
    have : Real.exp (-m * h) * Real.exp (-M * t)
        + (-1) * (Real.exp (-M * t) * Real.exp (-M * h))
        = Real.exp (-M * t) * (Real.exp (-m * h) - Real.exp (-M * h)) := by ring
    rw [this]
    exact mul_ne_zero (Real.exp_ne_zero _) hdiff
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add]
  exact mul_neg_of_neg_of_pos hc₂ hsq

/-- Reflection positivity of the two-pole kernel (reflected form
nonnegative for all weights, at some `t` and some `h ≠ 0`) forces both
residues to be nonnegative. No ghost poles. -/
theorem residues_nonneg_of_reflection_positive {c₁ c₂ m M t h : ℝ}
    (hmM : m ≠ M) (hh : h ≠ 0)
    (hRP : ∀ x y : ℝ, 0 ≤ reflectedForm c₁ c₂ m M t h x y) :
    0 ≤ c₁ ∧ 0 ≤ c₂ := by
  constructor
  · by_contra hc₁
    rw [not_le] at hc₁
    -- Swap the roles of the two poles.
    have hswap : ∀ x y : ℝ, 0 ≤ reflectedForm c₂ c₁ M m t h x y := by
      intro x y
      have hthis := hRP x y
      rw [reflectedForm_eq] at hthis
      rw [reflectedForm_eq, add_comm]
      exact hthis
    exact absurd (hswap _ _)
      (not_le.mpr (ghost_pole_witness_neg hc₁ (Ne.symm hmM) hh))
  · by_contra hc₂
    rw [not_le] at hc₂
    exact absurd (hRP _ _)
      (not_le.mpr (ghost_pole_witness_neg hc₂ hmM hh))

#print axioms reflectedForm_eq
#print axioms ghost_pole_witness_neg
#print axioms residues_nonneg_of_reflection_positive

end GhostPole
