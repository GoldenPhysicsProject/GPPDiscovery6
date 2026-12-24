import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.Order

/-!
# Complex Gram rank: conjugation is the rescue, global phase is the blind spot

Filed 2026-12-24 for Turbo audit (Millennium batch 23); not banked. Batches 1–22 are audit-clean at filed scope, nothing
banked. Turbo's batch-22 audit suggestions named the
conjugate-transpose complex form; Daniel's adjustment the same day
(Week 30, bridge `ba6f7399`): build conjectures straight in Lean,
let Lean decide, less falsifier/audit worry — bank gate unchanged.

Conjecture as first written: *batch 22's rank memory survives over
`ℂ` if transpose is replaced by conjugate transpose — and the only
new blindness is phase.* Lean's verdict:

1. **Rank/kernel memory is rescued.** For `A : Matrix (Fin m)
   (Fin n) ℂ`, `gramC A = Aᴴ * A` is Hermitian positive
   semidefinite, kills exactly the coefficient vectors `A` kills,
   and has exactly `A`'s rank. The column `(1, i)` that plain
   transpose read as zero (batch 22) now reads as `2`.
2. **Global phase is invisible.** Multiplying the whole family by
   a unit phase `c` (`star c * c = 1`) leaves the Gram matrix
   unchanged — a whole circle of blindness, where the real case
   (batch 20) lost only a mirror bit.
3. **Relative phase is visible.** Phasing one column against
   another changes the off-diagonal Gram entry: `[1, 1]` and
   `[1, i]` have different Gram matrices. So the reading forgets
   where the family sits on the circle, but remembers how its
   members sit relative to each other.

Scope label: finite-dimensional complex linear algebra. This
proves nothing about BSD, RH, or any prize.
-/

namespace ComplexGramRank

open Matrix
open scoped ComplexOrder

variable {m n : ℕ}

/-- The complex Gram matrix: conjugate transpose, not plain transpose. -/
def gramC (A : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Aᴴ * A

/-- The positivity mechanism: Gram energy is the family's own
energy, a sum of `star z * z` over its readings. -/
theorem star_dotProduct_gramC_mulVec (A : Matrix (Fin m) (Fin n) ℂ)
    (x : Fin n → ℂ) :
    star x ⬝ᵥ (gramC A *ᵥ x) = ∑ i, star ((A *ᵥ x) i) * (A *ᵥ x) i := by
  unfold gramC
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  rfl

/-- Hence the Gram form is nonnegative on every coefficient vector. -/
theorem star_dotProduct_gramC_mulVec_nonneg (A : Matrix (Fin m) (Fin n) ℂ)
    (x : Fin n → ℂ) :
    0 ≤ star x ⬝ᵥ (gramC A *ᵥ x) := by
  rw [star_dotProduct_gramC_mulVec]
  exact Finset.sum_nonneg fun i _ => star_mul_self_nonneg _

/-- The complex Gram matrix is Hermitian positive semidefinite. -/
theorem posSemidef_gramC (A : Matrix (Fin m) (Fin n) ℂ) :
    (gramC A).PosSemidef :=
  posSemidef_conjTranspose_mul_self A

/-- The kernel is remembered exactly, as over `ℝ`. -/
theorem gramC_mulVec_eq_zero_iff (A : Matrix (Fin m) (Fin n) ℂ)
    (x : Fin n → ℂ) :
    gramC A *ᵥ x = 0 ↔ A *ᵥ x = 0 :=
  conjTranspose_mul_self_mulVec_eq_zero A x

/-- Rectangular rank form over `ℂ`: the Gram matrix has the
family's rank, in any shape. -/
theorem rank_gramC (A : Matrix (Fin m) (Fin n) ℂ) :
    (gramC A).rank = A.rank :=
  rank_conjTranspose_mul_self A

/-- Gram singularity is exactly dependence over `ℂ` too. -/
theorem det_gramC_eq_zero_iff (A : Matrix (Fin m) (Fin n) ℂ) :
    (gramC A).det = 0 ↔ ∃ x ≠ 0, A *ᵥ x = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, (gramC_mulVec_eq_zero_iff A x).mp h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, (gramC_mulVec_eq_zero_iff A x).mpr h⟩

/-- The rescue, concretely: the column `(1, i)` that plain
transpose read as Gram `0` (batch 22) reads as `2` under
conjugation. -/
theorem conjTranspose_rescues :
    let B : Matrix (Fin 2) (Fin 1) ℂ := !![1; Complex.I]
    gramC B = !![2] := by
  ext i j
  fin_cases i; fin_cases j
  simp [gramC, Matrix.mul_apply, Finset.sum, Complex.ext_iff]
  norm_num

/-- Global phase blindness: a unit phase on the whole family is
invisible to the Gram reading — a circle of ambiguity where the
real case lost only a sign. -/
theorem gramC_smul_of_unit_phase (A : Matrix (Fin m) (Fin n) ℂ)
    {c : ℂ} (hc : star c * c = 1) :
    gramC (c • A) = gramC A := by
  unfold gramC
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul]

/-- Relative phase is visible: phasing one column against another
changes the Gram matrix. `[1, 1]` versus `[1, i]`. -/
theorem relative_phase_visible :
    gramC (!![1, 1] : Matrix (Fin 1) (Fin 2) ℂ) ≠
      gramC (!![1, Complex.I] : Matrix (Fin 1) (Fin 2) ℂ) := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [gramC, Matrix.mul_apply, Finset.sum] at h01
  have him := congrArg Complex.im h01
  simp at him

#print axioms star_dotProduct_gramC_mulVec
#print axioms star_dotProduct_gramC_mulVec_nonneg
#print axioms posSemidef_gramC
#print axioms gramC_mulVec_eq_zero_iff
#print axioms rank_gramC
#print axioms det_gramC_eq_zero_iff
#print axioms conjTranspose_rescues
#print axioms gramC_smul_of_unit_phase
#print axioms relative_phase_visible

end ComplexGramRank
