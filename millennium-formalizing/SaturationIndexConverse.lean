import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith

/-!
# Saturation / index: the converse direction (`|det P| = index`)

Filed 2026-12-16 for Turbo audit (Millennium batch 4); not banked.

`SaturationIndex.lean` proved the Gram identity
`det (Pᵀ * G * P) = (det P)² * det G` and recorded the interpretation
`|det P| = [V : W]` as standard-but-not-reproved. This file closes that
gap by survey + wrapper: Mathlib already contains the Smith normal form
machinery (`smithNormalFormCoeffs`, `smithNormalFormTopBasis`,
`smithNormalFormBotBasis` in `Mathlib/LinearAlgebra/FreeModule/Finite/Quotient.lean`)
and the resulting theorem

  `Submodule.natAbs_det_basis_change` :
    `(b.det ((↑) ∘ bN)).natAbs = Nat.card (M ⧸ N)`

in `Mathlib/LinearAlgebra/FreeModule/Finite/CardQuotient.lean`, whose proof
runs exactly through Smith normal form (diagonal coefficients `a i`,
quotient `Π i, ZMod (a i).natAbs`). So the index interpretation is a
theorem we can cite, not an assumption. Below we restate it in matrix
form, combine it with the Gram identity to get

  `det Gram_W = [V : W]² * det Gram_V`   (index squared, literally),

and record the determinant-divisibility consequences: target determinant
divides produced determinant, and refining a produced sublattice
(`P₂ = P₁ * R`) divides determinants/indices. The saturation criterion
then reads: produced Gram determinant equals target (nonzero) iff the
index is 1, i.e. nothing is missing.
-/

namespace MillenniumFormalizing

open Matrix Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- **Index = |det P|, matrix form.** If `b` is a `ℤ`-basis of `M`, `N ≤ M`
a full-rank submodule with `ℤ`-basis `bN`, and `P` the matrix expressing
the `bN` basis vectors in the `b` basis, then `|det P|` is the index
`Nat.card (M ⧸ N)`. This is Mathlib's Smith-normal-form theorem
`Submodule.natAbs_det_basis_change`, restated for the matrix `P`. -/
theorem index_eq_natAbs_det_matrix (b : Basis ι ℤ M) (N : Submodule ℤ M)
    (bN : Basis ι ℤ N) :
    Nat.card (M ⧸ N) = (b.toMatrix ((↑) ∘ bN)).det.natAbs := by
  rw [← Submodule.natAbs_det_basis_change b N bN, Basis.det_apply]

/-- Concrete sublattice form: for `N ≤ (ι → ℤ)` with basis `bN`, the index
is `|det P|` for `P` the coordinate matrix of the `bN` vectors. -/
theorem index_eq_natAbs_det_sublattice (N : Submodule ℤ (ι → ℤ))
    (bN : Basis ι ℤ N) :
    Nat.card ((ι → ℤ) ⧸ N) =
      ((Pi.basisFun ℤ ι).toMatrix ((↑) ∘ bN)).det.natAbs :=
  index_eq_natAbs_det_matrix (Pi.basisFun ℤ ι) N bN

/-- Gram identity, repeated from `SaturationIndex.lean` so this file is
self-contained. -/
theorem gram_det_change_basis' (G P : Matrix ι ι ℤ) :
    (Pᵀ * G * P).det = (P.det) ^ 2 * G.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- **Saturation identity with literal index.** Produced Gram determinant
equals the squared index times the target Gram determinant:
`det Gram_W = [V : W]² * det Gram_V`. -/
theorem gram_det_eq_index_sq_mul (b : Basis ι ℤ M) (N : Submodule ℤ M)
    (bN : Basis ι ℤ N) (G : Matrix ι ι ℤ) :
    ((b.toMatrix ((↑) ∘ bN))ᵀ * G * (b.toMatrix ((↑) ∘ bN))).det
      = (Nat.card (M ⧸ N) : ℤ) ^ 2 * G.det := by
  rw [gram_det_change_basis', index_eq_natAbs_det_matrix b N bN]
  congr 1
  rw [← Int.natAbs_sq]

/-- **Determinant divisibility.** The target Gram determinant divides any
produced Gram determinant. -/
theorem gram_det_dvd_produced (G P : Matrix ι ι ℤ) :
    G.det ∣ (Pᵀ * G * P).det := by
  rw [gram_det_change_basis']
  exact Dvd.intro_left _ rfl

/-- **Refinement divisibility.** If a produced sublattice is refined,
`P₂ = P₁ * R`, then `det P₁ ∣ det P₂`: indices divide along chains of
produced sublattices, so saturation can only improve by integer factors. -/
theorem det_dvd_det_of_refinement (P₁ R : Matrix ι ι ℤ) :
    P₁.det ∣ (P₁ * R).det := by
  rw [Matrix.det_mul]
  exact dvd_mul_right _ _

/-- **Saturation criterion, index form (converse direction).** If the
target Gram determinant is nonzero and the produced Gram determinant
equals it, then the index is exactly 1: the produced witnesses are a
basis of the full lattice, nothing missing. -/
theorem index_eq_one_of_gram_det_eq (b : Basis ι ℤ M) (N : Submodule ℤ M)
    (bN : Basis ι ℤ N) (G : Matrix ι ι ℤ) (hG : G.det ≠ 0)
    (h : ((b.toMatrix ((↑) ∘ bN))ᵀ * G * (b.toMatrix ((↑) ∘ bN))).det
      = G.det) :
    Nat.card (M ⧸ N) = 1 := by
  rw [gram_det_eq_index_sq_mul b N bN G] at h
  have hsq : (Nat.card (M ⧸ N) : ℤ) ^ 2 = 1 := by
    have h0 : ((Nat.card (M ⧸ N) : ℤ) ^ 2 - 1) * G.det = 0 := by
      rw [sub_mul, one_mul, h, sub_self]
    rcases mul_eq_zero.mp h0 with h1 | h1
    · linarith
    · exact absurd h1 hG
  have : Nat.card (M ⧸ N) ^ 2 = 1 := by exact_mod_cast hsq
  exact Nat.pow_eq_one.mp this |>.resolve_right (by norm_num)

/-- Forward direction: index 1 forces produced Gram determinant to equal
the target. Together with the previous theorem, saturation (index 1) is
exactly detected by the Gram determinant audit, provided the target
determinant is nonzero. -/
theorem gram_det_eq_of_index_eq_one (b : Basis ι ℤ M) (N : Submodule ℤ M)
    (bN : Basis ι ℤ N) (G : Matrix ι ι ℤ)
    (h : Nat.card (M ⧸ N) = 1) :
    ((b.toMatrix ((↑) ∘ bN))ᵀ * G * (b.toMatrix ((↑) ∘ bN))).det
      = G.det := by
  rw [gram_det_eq_index_sq_mul b N bN G, h]
  simp

#print axioms index_eq_natAbs_det_matrix
#print axioms index_eq_natAbs_det_sublattice
#print axioms gram_det_eq_index_sq_mul
#print axioms gram_det_dvd_produced
#print axioms det_dvd_det_of_refinement
#print axioms index_eq_one_of_gram_det_eq
#print axioms gram_det_eq_of_index_eq_one

end MillenniumFormalizing
