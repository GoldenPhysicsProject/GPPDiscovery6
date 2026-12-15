import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith

/-!
# Saturation / index lemma (finite Gram-matrix form)

2026-12-15. Filed for Turbo audit; not banked.

Mathematical content: if `W ⊆ V` are free abelian groups of the same rank
with a bilinear pairing, and `P` is the integer matrix expressing a basis
of `W` in a basis of `V` (so `|det P| = [V : W]`, the index), then the
Gram matrices satisfy `Gram_W = Pᵀ * Gram_V * P`, hence

  `det Gram_W = (det P)² * det Gram_V = [V : W]² * det Gram_V`.

Positive-definiteness is not needed for the determinant identity itself;
it is what makes the determinants positive regulators/discriminants and
turns the identity into a saturation audit: produced witnesses are
complete iff their Gram determinant equals the target, and any excess
ratio is a perfect square measuring the index of what's missing.

This file formalizes the finite algebraic core over `ℤ` (and, by the same
proof, over any commutative ring). The identification `|det P| = [V:W]`
for a sublattice basis matrix is standard (Smith normal form) and is
recorded here as the interpretation, not reproved.
-/

namespace MillenniumFormalizing

open Matrix

variable {n : Type*} [DecidableEq n] [Fintype n]

/-- **Saturation/index lemma, Gram form.** Changing basis by an integer
matrix `P` multiplies the Gram determinant by `(det P)²`. -/
theorem gram_det_change_basis (G P : Matrix n n ℤ) :
    (Pᵀ * G * P).det = (P.det) ^ 2 * G.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- The excess of a produced Gram determinant over the target is a
perfect square (the squared index of the produced sublattice). -/
theorem gram_det_excess_is_square (G P : Matrix n n ℤ) :
    ∃ m : ℤ, (Pᵀ * G * P).det = m ^ 2 * G.det :=
  ⟨P.det, gram_det_change_basis G P⟩

/-- **Saturation criterion.** If the target Gram determinant is nonzero
and the produced Gram determinant equals it, then `det P = ±1`: the
produced witnesses form a basis of the full lattice (index 1, nothing
missing). Contrapositively, index `> 1` forces a strict square excess
whenever the target determinant is positive. -/
theorem saturated_of_gram_det_eq (G P : Matrix n n ℤ)
    (hG : G.det ≠ 0) (h : (Pᵀ * G * P).det = G.det) :
    P.det = 1 ∨ P.det = -1 := by
  rw [gram_det_change_basis] at h
  have hsq : (P.det) ^ 2 = 1 := by
    have : ((P.det) ^ 2 - 1) * G.det = 0 := by
      rw [sub_mul, one_mul, h, sub_self]
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact absurd h1 hG
  exact sq_eq_one_iff.mp hsq

/-- If the index is at least 2 in absolute value and the target
determinant is positive (the positive-definite/regulator case), the
produced Gram determinant is at least 4× the target: non-production is
quantitatively visible, never a small error. -/
theorem gram_det_ge_four_mul_of_index_ge_two (G P : Matrix n n ℤ)
    (hG : 0 < G.det) (hP : 2 ≤ |P.det|) :
    4 * G.det ≤ (Pᵀ * G * P).det := by
  rw [gram_det_change_basis]
  have hsq : 4 ≤ (P.det) ^ 2 := by
    have h1 : (2 : ℤ) ^ 2 ≤ |P.det| ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hP 2
    simpa [sq_abs] using h1
  exact mul_le_mul_of_nonneg_right hsq (le_of_lt hG)

/-- Worked example from the bench discussion: `diag(1,4)` and `diag(2,2)`
both have regulator 4, so the determinant alone cannot identify the
lattice or produce a basis. Reading audits; it does not manufacture. -/
example : (Matrix.diagonal ![1, 4] : Matrix (Fin 2) (Fin 2) ℤ).det = 4 ∧
    (Matrix.diagonal ![2, 2] : Matrix (Fin 2) (Fin 2) ℤ).det = 4 := by
  constructor <;> simp [Matrix.det_diagonal]

#print axioms gram_det_change_basis
#print axioms gram_det_excess_is_square
#print axioms saturated_of_gram_det_eq
#print axioms gram_det_ge_four_mul_of_index_ge_two

end MillenniumFormalizing
