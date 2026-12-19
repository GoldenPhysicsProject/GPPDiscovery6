import Mathlib.Tactic

/-!
# Forbidden diagonal: 2x2 positivity cannot identify the preserver (toy)

Filed 2026-12-19 for Turbo audit (Millennium batch 11); not banked.

Prompted by Vishwakarma, "Positivity preservers forbidden to operate
on diagonal blocks" (Trans. Amer. Math. Soc. 2020; arXiv:2002.00332):
entrywise positivity preservers in all dimensions are exactly the
absolutely monotonic functions (Schoenberg--Rudin), and the same
holds when they act only off the diagonal (Guillot--Rajaratnam),
while forbidding specified diagonal/principal blocks in between
admits the first non-absolutely-monotonic examples.

This file is the elementary 2x2 shadow of that landscape, and it is
a blindness statement in the sense of batches 2 and 8: in dimension
two, off-diagonal positivity preservation says almost nothing.

For a real symmetric 2x2 matrix `[[a, b], [b, d]]`, positive
semidefiniteness is `0 <= a`, `0 <= d`, `b^2 <= a * d`. Applying a
function `f` only to the off-diagonal entry preserves this for every
such matrix **if and only if** `f` is a pointwise contraction,
`(f b)^2 <= b^2` for every `b`. In particular `f b = -b` passes
every 2x2 off-diagonal test, although it is not absolutely
monotonic and fails as soon as it is allowed to touch a diagonal
entry. Dimension, and which blocks are forbidden, are what carry
the identification -- a fixed small test cannot.

Scope label: elementary toy. No classification theorem, no
Schoenberg--Rudin, no Guillot--Rajaratnam, and nothing about the
Weil form or RH is proved or claimed here.
-/

namespace OffDiagonalPositivity

/-- Positive semidefiniteness of the real symmetric 2x2 matrix
`[[a, b], [b, d]]`, in determinant form. -/
def PSD2 (a b d : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ d ∧ b ^ 2 ≤ a * d

/-- The exact 2x2 criterion: `f` applied only off the diagonal
preserves positivity for all 2x2 matrices iff `f` never enlarges
an entry in absolute value. -/
theorem offDiagonal_preserves_iff (f : ℝ → ℝ) :
    (∀ a b d : ℝ, PSD2 a b d → PSD2 a (f b) d) ↔
    ∀ b : ℝ, (f b) ^ 2 ≤ b ^ 2 := by
  constructor
  · intro h b
    -- The tightest test: a = d = |b|, where b^2 = a * d exactly.
    have htest : PSD2 |b| b |b| := by
      refine ⟨abs_nonneg b, abs_nonneg b, ?_⟩
      have hsq : |b| * |b| = b ^ 2 := by rw [← sq_abs]; ring
      rw [hsq]
    have hle := (h |b| b |b| htest).2.2
    have hsq : |b| * |b| = b ^ 2 := by rw [← sq_abs]; ring
    rwa [hsq] at hle
  · intro h a b d habd
    exact ⟨habd.1, habd.2.1, le_trans (h b) habd.2.2⟩

/-- Sign flip passes every 2x2 off-diagonal positivity test. -/
theorem neg_preserves_offDiagonal :
    ∀ a b d : ℝ, PSD2 a b d → PSD2 a (-b) d := by
  intro a b d habd
  exact ⟨habd.1, habd.2.1, by simpa using habd.2.2⟩

/-- But sign flip is forbidden on the diagonal: it sends the
positive diagonal entry `1` to `-1`. Which blocks a preserver may
touch changes the answer, already in this toy. -/
theorem neg_fails_on_diagonal :
    ¬ ∀ a : ℝ, 0 ≤ a → 0 ≤ -a := by
  intro h
  have := h 1 zero_le_one
  norm_num at this

/-- Every scaling by a constant of absolute value at most one also
passes the 2x2 off-diagonal test: the 2x2 preserver class is a
whole contraction ball, not a thin absolutely-monotonic cone. -/
theorem scale_preserves_offDiagonal {c : ℝ} (hc : c ^ 2 ≤ 1) :
    ∀ a b d : ℝ, PSD2 a b d → PSD2 a (c * b) d := by
  intro a b d habd
  refine ⟨habd.1, habd.2.1, ?_⟩
  calc (c * b) ^ 2 = c ^ 2 * b ^ 2 := by ring
    _ ≤ 1 * b ^ 2 := by
        apply mul_le_mul_of_nonneg_right hc (sq_nonneg b)
    _ = b ^ 2 := one_mul _
    _ ≤ a * d := habd.2.2

#print axioms offDiagonal_preserves_iff
#print axioms neg_preserves_offDiagonal
#print axioms neg_fails_on_diagonal
#print axioms scale_preserves_offDiagonal

end OffDiagonalPositivity
