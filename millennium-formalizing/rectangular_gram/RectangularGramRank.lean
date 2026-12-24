import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Basic.Complex.Basic

/-!
# Rectangular Gram rank: positivity is the load-bearing wall

Filed 2026-12-24 for Turbo audit (Millennium batch 22); not banked. Batches 1–21 are audit-clean at filed scope, nothing
banked. Daniel's standing directive relayed by Turbo today
(Week 30, bridge `5c9d01f8`): conjecture first, straight into Lean,
let Lean decide; a killed conjecture with its break line located
counts as progress. The named remainder after batch 21 was the
rectangular / Witt rank form.

Conjecture as first written: *a Gram matrix always remembers the
rank of the family that made it.* Lean's verdict, in two parts:

1. **True over `ℝ`, rectangular included.** For `A : Matrix (Fin m)
   (Fin n) ℝ`, `gram A = Aᵀ * A` has exactly the same kernel and
   exactly the same rank as `A`. So the Gram determinant vanishes
   iff some nonzero coefficient vector is killed by `A` itself —
   Gram singularity is column dependence, no more and no less.
   The mechanism is positivity: `x ⬝ᵥ gram A *ᵥ x = ∑ i, (A *ᵥ x) i ^ 2`.

2. **False without positivity — cheapest falsifiers.** Over `ℂ`
   with plain transpose (no conjugation), the single nonzero column
   `(1, i)` has Gram matrix `0`: rank `1` read as rank `0`. Over
   `ℝ` with the indefinite form `diag(1, -1)`, the nonzero column
   `(1, 1)` likewise has Gram matrix `0`. Transpose alone does not
   remember rank; the positive (conjugate) form does. That is the
   break line, located exactly: drop positivity and the reading can
   forget a whole direction, not just a mirror bit (batch 20) or an
   index square (batch 21).

Scope label: finite-dimensional real/complex linear algebra.
This proves nothing about BSD, RH, or any prize; it closes the
rectangular rank piece of the Gram promotion programme and names
positivity as the hypothesis that piece rests on.
-/

namespace RectangularGramRank

open Matrix

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}

/-- The Gram matrix of a rectangular real family. -/
def gram (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * A

/-- The positivity mechanism: the Gram quadratic form is a sum of
squares of the family's own readings. -/
theorem dotProduct_gram_mulVec (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (gram A *ᵥ x) = ∑ i, (A *ᵥ x) i ^ 2 := by
  unfold gram
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, sq]

/-- Hence the Gram form is nonnegative on every coefficient vector. -/
theorem dotProduct_gram_mulVec_nonneg (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (gram A *ᵥ x) := by
  rw [dotProduct_gram_mulVec]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- The kernel is remembered exactly: Gram kills a coefficient
vector iff the family itself does. -/
theorem gram_mulVec_eq_zero_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    gram A *ᵥ x = 0 ↔ A *ᵥ x = 0 := by
  constructor
  · intro h
    have h2 : ∑ i, (A *ᵥ x) i ^ 2 = 0 := by
      rw [← dotProduct_gram_mulVec, h, dotProduct_zero]
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg ((A *ᵥ x) i))).mp h2
    funext i
    have hi := this i (Finset.mem_univ i)
    simpa using pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hi
  · intro h
    unfold gram
    rw [← mulVec_mulVec, h, mulVec_zero]

/-- Rectangular rank form: the Gram matrix has the family's rank,
in any shape. -/
theorem rank_gram (A : Matrix (Fin m) (Fin n) ℝ) :
    (gram A).rank = A.rank :=
  rank_transpose_mul_self A

/-- Gram singularity is exactly dependence: the Gram determinant
vanishes iff some nonzero coefficients are killed by the family. -/
theorem det_gram_eq_zero_iff (A : Matrix (Fin m) (Fin n) ℝ) :
    (gram A).det = 0 ↔ ∃ x ≠ 0, A *ᵥ x = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, (gram_mulVec_eq_zero_iff A x).mp h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, (gram_mulVec_eq_zero_iff A x).mpr h⟩

/-- Full column rank is read faithfully: Gram determinant nonzero
iff no nonzero coefficients are killed. -/
theorem det_gram_ne_zero_iff (A : Matrix (Fin m) (Fin n) ℝ) :
    (gram A).det ≠ 0 ↔ ∀ x, A *ᵥ x = 0 → x = 0 := by
  rw [Ne, det_gram_eq_zero_iff]
  push Not
  constructor
  · intro h x hx
    by_contra hx0
    exact h x hx0 hx
  · intro h x hx0 hx
    exact hx0 (h x hx)

/-- Falsifier 1: over `ℂ`, plain transpose forgets rank. The nonzero
column `(1, i)` has zero Gram matrix. Conjugation — positivity —
is not decoration. -/
theorem complex_transpose_gram_forgets :
    let B : Matrix (Fin 2) (Fin 1) ℂ := !![1; Complex.I]
    B ≠ 0 ∧ Bᵀ * B = 0 := by
  constructor
  · intro h
    have := congrFun (congrFun h 0) 0
    simp at this
  · ext i j
    fin_cases i; fin_cases j; simp [Matrix.mul_apply, Finset.sum, Complex.I_mul_I]

/-- Falsifier 2: over `ℝ`, an indefinite form forgets rank. The
nonzero column `(1, 1)` has zero Gram matrix for `diag(1, -1)`. -/
theorem indefinite_gram_forgets :
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let J : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
    B ≠ 0 ∧ Bᵀ * J * B = 0 := by
  constructor
  · intro h
    have := congrFun (congrFun h 0) 0
    simp at this
  · ext i j
    fin_cases i; fin_cases j; simp [Matrix.mul_apply, Finset.sum]

#print axioms dotProduct_gram_mulVec
#print axioms dotProduct_gram_mulVec_nonneg
#print axioms gram_mulVec_eq_zero_iff
#print axioms rank_gram
#print axioms det_gram_eq_zero_iff
#print axioms det_gram_ne_zero_iff
#print axioms complex_transpose_gram_forgets
#print axioms indefinite_gram_forgets

end RectangularGramRank
