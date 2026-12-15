import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Finite Gram blindness

Filed 2026-12-15 for Turbo audit; not banked.

For `m = 2N + 1`, the even and odd binomial weights on `{0, …, m}` are
nonnegative, have disjoint nonempty supports, yet give identical Gram
matrices `∑ i, w i * i ^ (j + k)` for all `j, k ≤ N`.

Proof: the signed weights `(-1) ^ (m - i) * m.choose i` are the coefficients
of the `m`-th forward difference at `0`, which annihilates `x ↦ x ^ t` for
`t < m` (`fwdDiff_iter_pow_eq_zero_of_lt` + `fwdDiff_iter_eq_sum_shift`).
Since `m` is odd, the signed weight is `b i - a i`.
-/

open Finset

namespace GramBlindness

/-- Even binomial weights for `m = 2N + 1`. -/
def a (N i : ℕ) : ℝ := if Even i then ((2 * N + 1).choose i : ℝ) else 0

/-- Odd binomial weights for `m = 2N + 1`. -/
def b (N i : ℕ) : ℝ := if Odd i then ((2 * N + 1).choose i : ℝ) else 0

theorem a_nonneg (N i : ℕ) : 0 ≤ a N i := by
  unfold a; split <;> positivity

theorem b_nonneg (N i : ℕ) : 0 ≤ b N i := by
  unfold b; split <;> positivity

/-- Disjoint supports: at each index at least one weight vanishes. -/
theorem disjoint_supports (N i : ℕ) : a N i = 0 ∨ b N i = 0 := by
  rcases Nat.even_or_odd i with h | h
  · right; unfold b; rw [ite_eq_right (Nat.not_odd_iff_even.mpr h)]
  · left; unfold a; rw [ite_eq_right (Nat.not_even_iff_odd.mpr h)]

theorem a_zero_pos (N : ℕ) : 0 < a N 0 := by simp [a]

theorem b_one_pos (N : ℕ) : 0 < b N 1 := by
  unfold b
  rw [ite_eq_left ⟨0, rfl⟩, Nat.choose_one_right]
  positivity

theorem a_ne_b (N : ℕ) : a N ≠ b N := by
  intro h
  have h0 := congrFun h 0
  simp [a, b] at h0

/-- Key identity: `b i - a i` is the signed binomial weight
`(-1) ^ (m - i) * m.choose i` for `m = 2N + 1`. -/
theorem b_sub_a (N i : ℕ) :
    b N i - a N i = ((-1 : ℝ) ^ (2 * N + 1 - i)) * ((2 * N + 1).choose i : ℝ) := by
  rcases Nat.even_or_odd i with h | h
  · have hodd : Odd (2 * N + 1 - i) ∨ i > 2 * N + 1 := by
      rcases le_or_gt i (2 * N + 1) with hi | hi
      · left
        obtain ⟨r, hr⟩ := h
        exact ⟨N - r, by omega⟩
      · right; exact hi
    unfold a b
    rw [ite_eq_left h, ite_eq_right (Nat.not_odd_iff_even.mpr h)]
    rcases hodd with hodd | hi
    · rw [hodd.neg_one_pow]; ring
    · have : (2 * N + 1).choose i = 0 := Nat.choose_eq_zero_of_lt hi
      simp [this]
  · have heven : Even (2 * N + 1 - i) ∨ i > 2 * N + 1 := by
      rcases le_or_gt i (2 * N + 1) with hi | hi
      · left
        obtain ⟨r, hr⟩ := h
        exact ⟨N - r, by omega⟩
      · right; exact hi
    unfold a b
    rw [ite_eq_left h, ite_eq_right (Nat.not_even_iff_odd.mpr h)]
    rcases heven with heven | hi
    · rw [heven.neg_one_pow]; ring
    · have : (2 * N + 1).choose i = 0 := Nat.choose_eq_zero_of_lt hi
      simp [this]

/-- Moments agree: for `t ≤ 2N`, `∑ i ∈ range (2N+2), a N i * i^t = ∑ b N i * i^t`. -/
theorem moments_eq (N t : ℕ) (ht : t ≤ 2 * N) :
    ∑ i ∈ range (2 * N + 2), a N i * (i : ℝ) ^ t
      = ∑ i ∈ range (2 * N + 2), b N i * (i : ℝ) ^ t := by
  -- The signed sum vanishes by forward differences.
  have hzero : ∑ i ∈ range (2 * N + 2),
      ((-1 : ℝ) ^ (2 * N + 1 - i)) * ((2 * N + 1).choose i : ℝ) * (i : ℝ) ^ t = 0 := by
    have h := fwdDiff_iter_eq_sum_shift (M := ℝ) (G := ℝ) (h := 1)
      (fun r : ℝ => r ^ t) (2 * N + 1) 0
    have hlt : t < 2 * N + 1 := by omega
    rw [fwdDiff_iter_pow_eq_zero_of_lt hlt] at h
    simp only [Pi.zero_apply] at h
    calc ∑ i ∈ range (2 * N + 2),
          ((-1 : ℝ) ^ (2 * N + 1 - i)) * ((2 * N + 1).choose i : ℝ) * (i : ℝ) ^ t
        = ∑ k ∈ range (2 * N + 1 + 1),
            (((-1 : ℤ) ^ (2 * N + 1 - k) * (2 * N + 1).choose k : ℤ)) • ((0 : ℝ) + k • (1 : ℝ)) ^ t := by
          apply Finset.sum_congr
          · congr 1
          · intro i _
            simp [zsmul_eq_mul]
      _ = 0 := h.symm
  have hdiff : ∑ i ∈ range (2 * N + 2), (b N i - a N i) * (i : ℝ) ^ t = 0 := by
    rw [← hzero]
    apply Finset.sum_congr rfl
    intro i _
    rw [b_sub_a]
  -- hdiff : ∑ (b - a) * · = 0; convert to difference of sums below.
  have hdiff' : (∑ i ∈ range (2 * N + 2), b N i * (i : ℝ) ^ t)
      - ∑ i ∈ range (2 * N + 2), a N i * (i : ℝ) ^ t = 0 := by
    rw [← Finset.sum_sub_distrib]
    rw [← hdiff]
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact (sub_eq_zero.mp hdiff').symm

/-- **Finite Gram blindness.** The even/odd binomial weights for `m = 2N+1`
are nonnegative, disjointly supported, distinct, and have identical Gram
matrices in degrees `j, k ≤ N`. -/
theorem gram_blindness (N : ℕ) :
    (∀ i, 0 ≤ a N i) ∧ (∀ i, 0 ≤ b N i)
    ∧ (∀ i, a N i = 0 ∨ b N i = 0)
    ∧ a N ≠ b N
    ∧ ∀ j k : ℕ, j ≤ N → k ≤ N →
        ∑ i ∈ range (2 * N + 2), a N i * (i : ℝ) ^ (j + k)
          = ∑ i ∈ range (2 * N + 2), b N i * (i : ℝ) ^ (j + k) := by
  refine ⟨a_nonneg N, b_nonneg N, disjoint_supports N, a_ne_b N, fun j k hj hk => ?_⟩
  exact moments_eq N (j + k) (by omega)

#print axioms gram_blindness

end GramBlindness
