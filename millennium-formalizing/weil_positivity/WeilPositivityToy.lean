import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Positivity

/-!
# Finite Weil-positivity toy: Gram matrix of exponentials

Filed 2026-12-16 for Turbo audit (Millennium batch 6); not banked.

A finite, explicit-formula-shaped model of Weil positivity, connecting
the ghost-pole falsifier (`os_reconstruction/GhostPoleNPole.lean`) to
Gram-matrix positivity.

The model: a finite "spectral side" consisting of poles at distinct
rates `m i` with residues `c i`, giving the exponential kernel
`K(s) = ∑ i, c i * exp (-(m i) * s)`. Test weights `x` sit at times
`t, t+h, …, t+(n-1)h`; the Weil-shaped quadratic form is the Hankel
Gram form

  `Q(x) = ∑ j l, x j * x l * K ((t + j*h) + (t + l*h))`
        `= ∑ i, c i * (modeSum i)^2`,

one square per pole, weighted by its residue — exactly the shape of
the Weil explicit formula, where the form is a sum over zeros of
`|ĝ(γ)|^2` and positivity is the statement that every spectral
contribution enters with a nonnegative weight. A negative residue is
the finite analogue of a ghost pole / off-line contribution.

Results, for distinct rates and `h ≠ 0`:
* `gram_posSemidef_iff`: the Hankel Gram matrix is positive
  semidefinite iff every residue is nonnegative (no ghosts).
* `gram_posDef_iff`: it is positive definite iff every residue is
  strictly positive.
* `gram_eq_conj`: `Gram = Vᵀ * diagonal c * V` with
  `V i j = exp (-(m i) * (t + j*h))` — positivity is congruence to the
  residue diagonal.
* `det_gram`: `det Gram = (∏ i, c i) * (det V)^2` — the determinant
  audit: sign/vanishing of the Gram determinant reads off the residues.

Honest scope: finite poles, finite test weights, real rates. This is
not the Weil form, not RH, and says nothing about ζ or e_corr. It is
the finite certificate shape: Gram positivity ⟺ no negative spectral
residue, with Vandermonde isolation as the production of witnesses.
-/

open Finset Matrix

namespace WeilPositivityToy

variable {n : ℕ}

/-- Finite spectral kernel `K(s) = ∑ i, c i * exp (-(m i) * s)`. -/
noncomputable def kernel (c m : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∑ i, c i * Real.exp (-(m i) * s)

/-- Hankel Gram matrix of the kernel at times `t + j*h`:
`G j l = K ((t + j*h) + (t + l*h))`. -/
noncomputable def gram (c m : Fin n → ℝ) (t h : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun j l => kernel c m (2 * t + ((j : ℕ) + (l : ℕ) : ℕ) * h)

/-- Mode sum of pole `i` against test weights `x`. -/
noncomputable def modeSum (m : Fin n → ℝ) (t h : ℝ) (x : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  ∑ j, x j * Real.exp (-(m i) * (t + (j : ℕ) * h))

/-- The Weil-shaped form `Q(x) = xᵀ G x`. -/
noncomputable def weilForm (c m : Fin n → ℝ) (t h : ℝ) (x : Fin n → ℝ) : ℝ :=
  star x ⬝ᵥ (gram c m t h *ᵥ x)

/-- **Spectral splitting.** The Weil form is a sum of squares, one per
pole, weighted by the residue: `Q(x) = ∑ i, c i * (modeSum i)^2`. -/
theorem weilForm_eq_sum (c m : Fin n → ℝ) (t h : ℝ) (x : Fin n → ℝ) :
    weilForm c m t h x = ∑ i, c i * (modeSum m t h x i) ^ 2 := by
  have hexp : ∀ (i : Fin n) (j l : Fin n),
      Real.exp (-(m i) * (t + (j : ℕ) * h))
          * Real.exp (-(m i) * (t + (l : ℕ) * h))
        = Real.exp (-(m i) * (2 * t + ((j : ℕ) + (l : ℕ) : ℕ) * h)) := by
    intro i j l
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hform : weilForm c m t h x
      = ∑ j, ∑ l, x j * x l * kernel c m (2 * t + ((j : ℕ) + (l : ℕ) : ℕ) * h) := by
    unfold weilForm gram
    simp [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hform]
  unfold kernel modeSum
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

/-- The Gram matrix is symmetric (Hermitian over ℝ). -/
theorem gram_isHermitian (c m : Fin n → ℝ) (t h : ℝ) :
    (gram c m t h).IsHermitian := by
  ext j l
  simp [gram, add_comm]

/-- Mode sum factored through the ratio `r i = exp (-(m i) * h)`. -/
theorem modeSum_eq (m : Fin n → ℝ) (t h : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    modeSum m t h x i
      = Real.exp (-(m i) * t) * ∑ j, x j * (Real.exp (-(m i) * h)) ^ (j : ℕ) := by
  unfold modeSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hexp : Real.exp (-(m i) * (t + (j : ℕ) * h))
      = Real.exp (-(m i) * t) * (Real.exp (-(m i) * h)) ^ (j : ℕ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- Distinct rates give distinct ratios when `h ≠ 0`. -/
theorem ratio_injective {m : Fin n → ℝ} (hm : Function.Injective m)
    {h : ℝ} (hh : h ≠ 0) :
    Function.Injective fun i => Real.exp (-(m i) * h) := by
  intro i j hij
  have harg : -(m i) * h = -(m j) * h := Real.exp_injective hij
  have hmj : m i = m j := by
    have := mul_right_cancel₀ hh harg
    linarith
  exact hm hmj

/-- **Isolating witness** (Vandermonde): weights whose mode sum is
`exp (-(m k) * t)` at pole `k` and `0` elsewhere. -/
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
  have hi : ∑ j : Fin n, r i ^ (j : ℕ) * x j
      = (Pi.single k (1 : ℝ) : Fin n → ℝ) i := by
    have hxi := congrFun hx i
    simpa [Matrix.mulVec, Matrix.vandermonde_apply, dotProduct] using hxi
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

/-- Isolating weights are nonzero (their `k`-mode sum is not). -/
theorem isolating_ne_zero {m : Fin n → ℝ} {t h : ℝ} {x : Fin n → ℝ}
    {k : Fin n}
    (hx : ∀ i, modeSum m t h x i
      = if i = k then Real.exp (-(m k) * t) else 0) : x ≠ 0 := by
  intro hx0
  have hk := hx k
  simp [hx0, modeSum] at hk
  exact Real.exp_ne_zero _ hk.symm

/-- Weil form at isolating weights for pole `k` reads off the residue:
`Q(x) = c k * exp (-(m k) * t)^2`. -/
theorem weilForm_isolating {c m : Fin n → ℝ} {t h : ℝ} {x : Fin n → ℝ}
    {k : Fin n}
    (hx : ∀ i, modeSum m t h x i
      = if i = k then Real.exp (-(m k) * t) else 0) :
    weilForm c m t h x = c k * (Real.exp (-(m k) * t)) ^ 2 := by
  rw [weilForm_eq_sum]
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
  simp

/-- **Finite Weil positivity ⟺ no ghost residue.** For distinct rates
and `h ≠ 0`, the Hankel Gram matrix is positive semidefinite iff every
residue is nonnegative. -/
theorem gram_posSemidef_iff {c m : Fin n → ℝ} (hm : Function.Injective m)
    (t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (gram c m t h).PosSemidef ↔ ∀ i, 0 ≤ c i := by
  constructor
  · intro hPSD k
    obtain ⟨x, hx⟩ := exists_isolating_weights hm t hh k
    have hnonneg := hPSD.dotProduct_mulVec_nonneg (x := x)
    rw [← weilForm] at hnonneg
    rw [weilForm_isolating hx] at hnonneg
    exact nonneg_of_mul_nonneg_left hnonneg
      (sq_pos_of_ne_zero (Real.exp_ne_zero _))
  · intro hc
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gram_isHermitian c m t h) fun x => ?_
    change 0 ≤ weilForm c m t h x
    rw [weilForm_eq_sum]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)

/-- Nonzero weights have a nonzero mode sum somewhere (Vandermonde
injectivity): the test weights see every pole. -/
theorem exists_modeSum_ne_zero {m : Fin n → ℝ} (hm : Function.Injective m)
    (t : ℝ) {h : ℝ} (hh : h ≠ 0) {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ i, modeSum m t h x i ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hx
  set r : Fin n → ℝ := fun i => Real.exp (-(m i) * h) with hr
  have hdet : (Matrix.vandermonde r).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (ratio_injective hm hh)
  have hunit : IsUnit (Matrix.vandermonde r) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hVx : Matrix.vandermonde r *ᵥ x = 0 := by
    ext i
    have hi := hcon i
    rw [modeSum_eq] at hi
    have hsum : ∑ j, x j * (Real.exp (-(m i) * h)) ^ (j : ℕ) = 0 :=
      (mul_eq_zero.mp hi).resolve_left (Real.exp_ne_zero _)
    simp [Matrix.mulVec, Matrix.vandermonde_apply, dotProduct]
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => by ring
  exact (Matrix.mulVec_injective_of_isUnit hunit) (by rw [hVx]; simp)

/-- **Strict finite Weil positivity ⟺ all residues positive.** -/
theorem gram_posDef_iff {c m : Fin n → ℝ} (hm : Function.Injective m)
    (t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (gram c m t h).PosDef ↔ ∀ i, 0 < c i := by
  constructor
  · intro hPD k
    have hge : 0 ≤ c k :=
      ((gram_posSemidef_iff hm t hh).mp hPD.posSemidef) k
    obtain ⟨x, hx⟩ := exists_isolating_weights hm t hh k
    have hpos := hPD.dotProduct_mulVec_pos (isolating_ne_zero hx)
    rw [← weilForm, weilForm_isolating hx] at hpos
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at hpos
      simp at hpos
    · exact hlt
  · intro hc
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (gram_isHermitian c m t h) fun {x} hx => ?_
    change 0 < weilForm c m t h x
    rw [weilForm_eq_sum]
    obtain ⟨i, hi⟩ := exists_modeSum_ne_zero hm t hh hx
    refine Finset.sum_pos' (fun j _ =>
      mul_nonneg (hc j).le (sq_nonneg _)) ⟨i, Finset.mem_univ i, ?_⟩
    exact mul_pos (hc i) (sq_pos_of_ne_zero hi)

/-- The mode matrix `V i j = exp (-(m i) * (t + j*h))`. -/
noncomputable def modeMatrix (m : Fin n → ℝ) (t h : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => Real.exp (-(m i) * (t + (j : ℕ) * h))

/-- **Congruence factorization.** `Gram = Vᵀ * diagonal c * V`:
positivity of the Gram matrix is congruence to the residue diagonal. -/
theorem gram_eq_conj (c m : Fin n → ℝ) (t h : ℝ) :
    gram c m t h
      = (modeMatrix m t h)ᵀ * Matrix.diagonal c * modeMatrix m t h := by
  ext j l
  have hexp : ∀ i : Fin n,
      Real.exp (-(m i * (t + (j : ℕ) * h)))
          * Real.exp (-(m i * (t + (l : ℕ) * h)))
        = Real.exp (-(m i * (2 * t + ((j : ℕ) + (l : ℕ) : ℕ) * h))) := by
    intro i
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  simp [gram, kernel, modeMatrix, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hexp' := hexp i
  push_cast at hexp'
  rw [← hexp']
  ring

/-- **Determinant audit.** `det Gram = (∏ i, c i) * (det V)^2`: the Gram
determinant vanishes or changes sign exactly with the residues. -/
theorem det_gram (c m : Fin n → ℝ) (t h : ℝ) :
    (gram c m t h).det
      = (∏ i, c i) * (modeMatrix m t h).det ^ 2 := by
  rw [gram_eq_conj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal]
  ring

#print axioms weilForm_eq_sum
#print axioms gram_posSemidef_iff
#print axioms gram_posDef_iff
#print axioms gram_eq_conj
#print axioms det_gram

end WeilPositivityToy
