import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Gram data cannot orient: the general square case

Filed 2026-12-23 for Turbo audit (Millennium batch 20); not banked. Batches 1–19 are audit-clean at filed toy scope,
nothing banked. Daniel's direction after batch 19: make the toys
the real thing — general theorems, exact hypotheses, no stipulated
spectra. This is the first of the four promotions he named
(GramCannotOrient, general), at the scope that is honestly
provable in one step: square coordinate matrices, i.e. basis
configurations. The rectangular / dependent-family Witt-extension
form is *not* claimed here.

For a square real matrix `A` (columns = the configuration's
vectors in coordinates), the Gram matrix is `Aᵀ * A`. Proved:

1. `det (gram A) = (det A) ^ 2`: Gram data see squared volume.
2. Equal Gram matrices give equal squared determinants: the
   orientation sign is the only thing the determinant can lose.
3. If `A` is invertible and `gram B = gram A`, then `B = Q * A`
   for an orthogonal `Q` (`Qᵀ * Q = 1`): Gram data determine a
   basis configuration up to exactly an orthogonal transformation.
4. Conversely, orthogonal left-multiplication preserves Gram.
5. An orthogonal matrix has determinant `1` or `-1`.
6. The sign really is invisible: in every dimension `n + 1 ≥ 1`,
   the reflection flipping the first coordinate has the same Gram
   matrix as the identity (`1`) but determinant `-1` against `1`.

Bench reading, at this scope only: pairwise/Gram readings audit a
configuration up to orthogonal motion, and the mirror bit —
orientation — is exactly the datum they cannot supply; it must be
anchored from outside the Gram data. Nothing here proves anything
about e_corr, primes, or RH.

Scope label: finite-dimensional real linear algebra, square case.
No e_corr, no Weil form, no RH is proved or claimed here.
-/

namespace GramCannotOrientGeneral

open Matrix

variable {n : ℕ} {A B Q : Matrix (Fin n) (Fin n) ℝ}

/-- The Gram matrix of a square coordinate matrix. -/
def gram (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * A

/-- Gram data see squared volume: `det (gram A) = (det A) ^ 2`. -/
theorem det_gram (A : Matrix (Fin n) (Fin n) ℝ) :
    (gram A).det = A.det ^ 2 := by
  unfold gram
  rw [det_mul, det_transpose, sq]

/-- Equal Gram matrices have equal squared determinants: at most
the orientation sign can differ. -/
theorem det_sq_eq_of_gram_eq (h : gram B = gram A) :
    B.det ^ 2 = A.det ^ 2 := by
  rw [← det_gram B, ← det_gram A, h]

/-- Orthogonal left-multiplication preserves the Gram matrix. -/
theorem gram_orthogonal_mul (hQ : Qᵀ * Q = 1)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    gram (Q * A) = gram A := by
  unfold gram
  rw [transpose_mul, ← mul_assoc, mul_assoc Aᵀ Qᵀ Q, hQ, mul_one]

/-- An orthogonal matrix has determinant `1` or `-1`. -/
theorem det_eq_one_or_neg_one_of_orthogonal (hQ : Qᵀ * Q = 1) :
    Q.det = 1 ∨ Q.det = -1 := by
  have h : Q.det ^ 2 = 1 := by
    have := congrArg Matrix.det hQ
    rwa [det_mul, det_transpose, det_one, ← sq] at this
  exact sq_eq_one_iff.mp h

/-- The promotion: if `A` is invertible and `B` has the same Gram
matrix as `A`, then `B = Q * A` for an orthogonal `Q`. Gram data
determine a basis configuration up to exactly an orthogonal
transformation — no more, and by the reflection example below,
no less. -/
theorem exists_orthogonal_of_gram_eq [Invertible A]
    (h : gram B = gram A) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Qᵀ * Q = 1 ∧ B = Q * A := by
  refine ⟨B * A⁻¹, ?_, ?_⟩
  · -- (B * A⁻¹)ᵀ * (B * A⁻¹) = (A⁻¹)ᵀ * (Bᵀ * B) * A⁻¹
    --                         = (A⁻¹)ᵀ * (Aᵀ * A) * A⁻¹ = 1
    have hgram : Bᵀ * B = Aᵀ * A := h
    have h1 : (A⁻¹)ᵀ * Aᵀ = 1 := by
      rw [← transpose_mul, Matrix.mul_inv_of_invertible, transpose_one]
    have h2 : A * A⁻¹ = 1 := Matrix.mul_inv_of_invertible A
    calc (B * A⁻¹)ᵀ * (B * A⁻¹)
        = (A⁻¹)ᵀ * (Bᵀ * B) * A⁻¹ := by
          rw [transpose_mul]
          simp only [mul_assoc]
      _ = (A⁻¹)ᵀ * (Aᵀ * A) * A⁻¹ := by rw [hgram]
      _ = ((A⁻¹)ᵀ * Aᵀ) * (A * A⁻¹) := by simp only [mul_assoc]
      _ = 1 := by rw [h1, h2, mul_one]
  · rw [mul_assoc, Matrix.inv_mul_of_invertible, mul_one]

/-- The orientation sign really is invisible to Gram data, in every
dimension `n + 1 ≥ 1`: reflecting the first coordinate gives the
same Gram matrix as the identity, but determinant `-1` against
`1`. So no function of the Gram matrix can return the orientation
sign. -/
theorem reflection_same_gram_opposite_det (n : ℕ) :
    ∃ R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      gram R = gram (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        ∧ R.det = -1
        ∧ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1 := by
  refine ⟨diagonal (fun i => if i = 0 then -1 else 1), ?_, ?_, det_one⟩
  · unfold gram
    rw [diagonal_transpose, diagonal_mul_diagonal, transpose_one,
      one_mul]
    congr 1
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  · rw [det_diagonal]
    rw [Finset.prod_eq_single 0]
    · simp
    · intro i _ hi
      simp [hi]
    · simp

end GramCannotOrientGeneral

#print axioms GramCannotOrientGeneral.det_gram
#print axioms GramCannotOrientGeneral.det_sq_eq_of_gram_eq
#print axioms GramCannotOrientGeneral.gram_orthogonal_mul
#print axioms GramCannotOrientGeneral.det_eq_one_or_neg_one_of_orthogonal
#print axioms GramCannotOrientGeneral.exists_orthogonal_of_gram_eq
#print axioms GramCannotOrientGeneral.reflection_same_gram_opposite_det
