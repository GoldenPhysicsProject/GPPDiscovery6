import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Positivity

/-!
# Ghost-pole reflection-positivity falsifier (n-pole finite test)

Filed 2026-12-16 for Turbo audit (Millennium batch 4); not banked.

Generalizes `GhostPoleFalsifier.lean` (two poles) to finitely many poles.
For an `n`-pole exponential kernel

  `K(s) = ∑ i, c i * exp (-(m i) * s)`

with distinct rates `m` (injective), the reflected form at times
`t, t+h, …, t+(n-1)h` with weights `x` splits as a sum of squares, one
per pole:

  `Q(x) = ∑ i, c i * (∑ j, x j * exp (-(m i) * (t + j*h)))^2`.

The Vandermonde matrix of the ratios `r i = exp (-(m i) * h)` is
nonsingular (distinct rates, `h ≠ 0`), so for each pole `k` there are
weights `x` isolating it exactly: the mode sum is `exp (-(m k) * t)` for
`i = k` and `0` for `i ≠ k`. Hence `Q(x) = c k * exp (-(m k) * t)^2`,
strictly negative if `c k < 0`. Reflection positivity of the finite
reflected form (at any `t`, any `h ≠ 0`) therefore forces every residue
`c i ≥ 0`; conversely nonnegative residues clearly give `Q(x) ≥ 0`.

Honest scope: finite-pole kernels and the finite reflected form only.
No general spectral measures, no continuum OS axiom, nothing about
e_corr or the zeros. This is the input-assumption test for the OS
skeleton, at the place Trinchero (arXiv:1703.07735) says it can fail.
-/

open Finset

namespace GhostPoleNPole

variable {n : ℕ}

/-- `n`-pole exponential kernel `K(s) = ∑ i, c i * exp (-(m i) * s)`. -/
noncomputable def kernel (c m : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∑ i, c i * Real.exp (-(m i) * s)

/-- Reflected form at times `t + j*h` (`j : Fin n`) with weights `x`:
`∑ j l, x j * x l * K ((t + j*h) + (t + l*h))`. -/
noncomputable def reflectedForm (c m : Fin n → ℝ) (t h : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ j, ∑ l, x j * x l * kernel c m (2 * t + ((j : ℕ) + (l : ℕ) : ℕ) * h)

/-- Mode sum of pole `i` against weights `x`. -/
noncomputable def modeSum (m : Fin n → ℝ) (t h : ℝ) (x : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  ∑ j, x j * Real.exp (-(m i) * (t + (j : ℕ) * h))

/-- The reflected form splits as a sum of squares, one per pole. -/
theorem reflectedForm_eq (c m : Fin n → ℝ) (t h : ℝ) (x : Fin n → ℝ) :
    reflectedForm c m t h x = ∑ i, c i * (modeSum m t h x i) ^ 2 := by
  have hexp : ∀ (i : Fin n) (j l : Fin n),
      Real.exp (-(m i) * (t + (j : ℕ) * h))
          * Real.exp (-(m i) * (t + (l : ℕ) * h))
        = Real.exp (-(m i) * (2 * t + ((j : ℕ) + (l : ℕ) : ℕ) * h)) := by
    intro i j l
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  unfold reflectedForm kernel modeSum
  simp only [Finset.mul_sum]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq, Finset.sum_mul_sum Finset.univ Finset.univ
    (fun j => x j * Real.exp (-(m i) * (t + (j : ℕ) * h)))
    (fun j => x j * Real.exp (-(m i) * (t + (j : ℕ) * h))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hexp i j l]
  ring

/-- Mode sum factored through the ratio `r i = exp (-(m i) * h)`:
`modeSum = exp (-(m i) * t) * ∑ j, x j * (r i) ^ j`. -/
theorem modeSum_eq (m : Fin n → ℝ) (t h : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    modeSum m t h x i
      = Real.exp (-(m i) * t) * ∑ j, x j * (Real.exp (-(m i) * h)) ^ (j : ℕ) := by
  unfold modeSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : Real.exp (-(m i) * (t + (j : ℕ) * h))
      = Real.exp (-(m i) * t) * (Real.exp (-(m i) * h)) ^ (j : ℕ) := by
    rw [← Real.exp_nat_mul]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [this]
  ring

/-- Distinct rates give distinct ratios when `h ≠ 0`. -/
theorem ratio_injective {m : Fin n → ℝ} (hm : Function.Injective m)
    {h : ℝ} (hh : h ≠ 0) :
    Function.Injective fun i => Real.exp (-(m i) * h) := by
  intro i j hij
  have harg : -(m i) * h = -(m j) * h := Real.exp_injective hij
  have : m i = m j := by
    have := mul_right_cancel₀ hh harg
    linarith
  exact hm this

/-- **Isolating witness.** For each pole `k` there are weights whose mode
sum is `exp (-(m k) * t)` at `k` and `0` at every other pole.
Vandermonde nonsingularity is the whole argument. -/
theorem exists_isolating_weights {m : Fin n → ℝ} (hm : Function.Injective m)
    (t : ℝ) {h : ℝ} (hh : h ≠ 0) (k : Fin n) :
    ∃ x : Fin n → ℝ, ∀ i, modeSum m t h x i
      = if i = k then Real.exp (-(m k) * t) else 0 := by
  set r : Fin n → ℝ := fun i => Real.exp (-(m i) * h) with hr
  have hdet : (Matrix.vandermonde r).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (ratio_injective hm hh)
  have hunit : IsUnit (Matrix.vandermonde r) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨x, hx⟩ :=
    (Matrix.mulVec_surjective_iff_isUnit.mpr hunit) (Pi.single k 1)
  refine ⟨x, fun i => ?_⟩
  have hi : ∑ j : Fin n, r i ^ (j : ℕ) * x j = (Pi.single k (1 : ℝ) : Fin n → ℝ) i := by
    have := congrFun hx i
    simpa [Matrix.mulVec, Matrix.vandermonde_apply, dotProduct] using this
  rw [modeSum_eq]
  have hsum : ∑ j : Fin n, x j * (Real.exp (-(m i) * h)) ^ (j : ℕ)
      = (Pi.single k (1 : ℝ) : Fin n → ℝ) i := by
    rw [← hi]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  by_cases hik : i = k
  · subst hik
    simp
  · simp [hik]

/-- **Ghost-pole falsifier, n poles.** If some residue is negative, the
isolating weights for that pole make the reflected form strictly
negative, at any `t` and any `h ≠ 0`. -/
theorem ghost_pole_witness_neg {c m : Fin n → ℝ} (hm : Function.Injective m)
    (t : ℝ) {h : ℝ} (hh : h ≠ 0) {k : Fin n} (hck : c k < 0) :
    ∃ x : Fin n → ℝ, reflectedForm c m t h x < 0 := by
  obtain ⟨x, hx⟩ := exists_isolating_weights hm t hh k
  refine ⟨x, ?_⟩
  rw [reflectedForm_eq]
  have hterm : ∀ i ∈ Finset.univ,
      c i * (modeSum m t h x i) ^ 2
        = if i = k then c k * (Real.exp (-(m k) * t)) ^ 2 else 0 := by
    intro i _
    rw [hx i]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Finset.univ k
    (fun _ => c k * (Real.exp (-(m k) * t)) ^ 2)]
  simp only [Finset.mem_univ, ite_true]
  exact mul_neg_of_neg_of_pos hck
    (sq_pos_of_ne_zero (Real.exp_ne_zero _))

/-- Reflection positivity of the `n`-pole kernel (reflected form
nonnegative for all weights, at some `t` and some `h ≠ 0`) forces every
residue nonnegative. No ghost poles. -/
theorem residues_nonneg_of_reflection_positive {c m : Fin n → ℝ}
    (hm : Function.Injective m) (t : ℝ) {h : ℝ} (hh : h ≠ 0)
    (hRP : ∀ x : Fin n → ℝ, 0 ≤ reflectedForm c m t h x) :
    ∀ i, 0 ≤ c i := by
  intro k
  by_contra hck
  rw [not_le] at hck
  obtain ⟨x, hx⟩ := ghost_pole_witness_neg hm t hh hck
  exact absurd (hRP x) (not_le.mpr hx)

/-- Converse: nonnegative residues give a nonnegative reflected form. -/
theorem reflection_positive_of_residues_nonneg {c m : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (t h : ℝ) (x : Fin n → ℝ) :
    0 ≤ reflectedForm c m t h x := by
  rw [reflectedForm_eq]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (hc i) (sq_nonneg _)

/-- The finite test is exact: for distinct rates and `h ≠ 0`, reflection
positivity of the reflected form is equivalent to all residues
nonnegative. -/
theorem reflection_positive_iff {c m : Fin n → ℝ}
    (hm : Function.Injective m) (t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (∀ x : Fin n → ℝ, 0 ≤ reflectedForm c m t h x) ↔ ∀ i, 0 ≤ c i :=
  ⟨residues_nonneg_of_reflection_positive hm t hh,
   fun hc x => reflection_positive_of_residues_nonneg hc t h x⟩

#print axioms reflectedForm_eq
#print axioms exists_isolating_weights
#print axioms ghost_pole_witness_neg
#print axioms residues_nonneg_of_reflection_positive
#print axioms reflection_positive_iff

end GhostPoleNPole
