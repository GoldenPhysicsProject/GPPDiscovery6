import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The index-squared law, general square case

Filed 2026-12-23 for Turbo audit (Millennium batch 21); not banked. Batches 1–20 are audit-clean at filed scope, nothing
banked. Daniel's direction relayed by Turbo on 2026-12-23 (Week 30,
bridge `a1b4ad02`): study the OpenAI BSD rank claim against batches
15–20; the promotable piece is Gram rank + index-squared + norm
anchor as general theorems. This batch does the index-squared piece
at the scope honestly provable in one step: square coordinate
matrices (full-rank families), any dimension.

Setup: `A` is a square real matrix whose columns are a family's
vectors in coordinates, so `gram A = Aᵀ * A` and `det (gram A)` is
the regulator-shaped quantity (Gram determinant). A second family
obtained by an integer change `M` — columns `A * M` — is the
sublattice / finite-index-subgroup shape: when both families span
the same lattice directions, `|det M|` is the index. Proved:

1. `gram (A * M) = Mᵀ * gram A * M` (congruence form).
2. `det (gram (A * M)) = det (gram A) * (det M) ^ 2` for real `M`.
3. Integer form: for `M` over `ℤ`, cast to `ℝ`,
   `det (gram (A * M)) = det (gram A) * (det M : ℝ) ^ 2`.
   So a subgroup's Gram determinant is the ambient one times the
   square of an integer — the index, when `|det M|` is the index.
4. Unimodular invariance: if `det M = 1` or `det M = -1` (a
   `GL(r, ℤ)` basis change), the Gram determinant is unchanged.
   In BSD language the regulator does not see the choice of basis
   of the free part — mirror/orientation invisibility (batch 20)
   is a feature here, not a loss.
5. Ghost shape: the Gram determinant alone cannot separate
   regulator from index — scaling one column by `2` multiplies
   the Gram determinant by `4 = 2 ^ 2`, indistinguishable from a
   regulator four times larger at index `1`. One external norm
   anchor (the actual index, or one saturated norm) is exactly
   the missing datum; with `det M` known and nonzero, the ambient
   Gram determinant is recovered by division.

Scope label: finite-dimensional real linear algebra, square case.
This does not prove anything about elliptic curves, BSD, Sha, or
the OpenAI claim; it formalizes the linear-algebra identity that
the regulator/index discussion rests on. The rectangular
(rank-deficient / torsion) form is not claimed.
-/

namespace IndexSquaredLaw

open Matrix

variable {n : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}

/-- The Gram matrix of a square coordinate matrix. -/
def gram (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * A

/-- Gram determinant is squared volume (batch 20, restated). -/
theorem det_gram (A : Matrix (Fin n) (Fin n) ℝ) :
    (gram A).det = A.det ^ 2 := by
  unfold gram
  rw [det_mul, det_transpose, sq]

/-- Congruence form: changing the family by `M` conjugates its
Gram matrix by `M`. -/
theorem gram_mul (A M : Matrix (Fin n) (Fin n) ℝ) :
    gram (A * M) = Mᵀ * gram A * M := by
  unfold gram
  rw [transpose_mul]
  simp only [mul_assoc]

/-- The index-squared law, real form: the new Gram determinant is
the old one times `(det M) ^ 2`. -/
theorem det_gram_mul (A M : Matrix (Fin n) (Fin n) ℝ) :
    (gram (A * M)).det = (gram A).det * M.det ^ 2 := by
  rw [det_gram, det_gram, det_mul, mul_pow]

/-- The index-squared law, integer form: for an integer change
`M`, the subgroup Gram determinant is the ambient Gram
determinant times the square of the integer `det M` — the index,
when `|det M|` is the index of the subgroup. -/
theorem det_gram_int_mul (A : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℤ) :
    (gram (A * M.map fun x => (x : ℝ))).det
      = (gram A).det * (M.det : ℝ) ^ 2 := by
  rw [det_gram_mul, ← Int.cast_det]

/-- Unimodular invariance: a `GL(r, ℤ)`-shaped change
(`det M = ±1`) leaves the Gram determinant exactly unchanged.
The regulator does not see the basis choice. -/
theorem det_gram_eq_of_det_eq_one_or_neg_one
    (hM : M.det = 1 ∨ M.det = -1) :
    (gram (A * M)).det = (gram A).det := by
  rw [det_gram_mul]
  rcases hM with h | h <;> rw [h] <;> norm_num

/-- Integer unimodular invariance, same statement over `ℤ`. -/
theorem det_gram_int_eq_of_det_eq_one_or_neg_one
    (A : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : M.det = 1 ∨ M.det = -1) :
    (gram (A * M.map fun x => (x : ℝ))).det = (gram A).det := by
  rw [det_gram_int_mul]
  rcases hM with h | h <;> rw [h] <;> norm_num

/-- The ghost: Gram determinant alone cannot separate regulator
from index. Doubling one column (index `2` shape) multiplies the
Gram determinant by `4`, the same reading as a four-times-larger
ambient Gram determinant at index `1`. -/
theorem det_gram_double_first_column (n : ℕ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (gram (A * diagonal (fun i => if i = 0 then (2 : ℝ) else 1))).det
      = (gram A).det * 4 := by
  rw [det_gram_mul, det_diagonal]
  rw [Finset.prod_eq_single 0]
  · norm_num
  · intro i _ hi
    simp [hi]
  · simp

/-- The norm anchor: with the index datum `det M` known and
nonzero, the ambient Gram determinant is recovered exactly from
the subgroup reading by dividing out the square. One external
number closes the ghost ambiguity, and this is the formula. -/
theorem det_gram_eq_div_of_det_ne_zero (hM : M.det ≠ 0) :
    (gram A).det = (gram (A * M)).det / M.det ^ 2 := by
  rw [det_gram_mul]
  field_simp

end IndexSquaredLaw

#print axioms IndexSquaredLaw.det_gram
#print axioms IndexSquaredLaw.gram_mul
#print axioms IndexSquaredLaw.det_gram_mul
#print axioms IndexSquaredLaw.det_gram_int_mul
#print axioms IndexSquaredLaw.det_gram_eq_of_det_eq_one_or_neg_one
#print axioms IndexSquaredLaw.det_gram_int_eq_of_det_eq_one_or_neg_one
#print axioms IndexSquaredLaw.det_gram_double_first_column
#print axioms IndexSquaredLaw.det_gram_eq_div_of_det_ne_zero
