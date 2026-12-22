import Mathlib.Tactic

/-!
# Coherence is checkable, and it leaves exactly two choices (toy)

Filed 2026-12-22 for Turbo audit (Millennium batch 17); not banked. Batch 16 passed Turbo's audit on 2026-12-21, so
batches 1–16 are audit-clean at filed toy scope, nothing banked.

Batch 16 proved the orientation signs are locked: products of
oriented readings are already fixed by Gram data, so the missing
datum is one global mirror bit, not a sign per pair. This batch
turns that into the check itself. Take three nonzero oriented
readings `a, b, c` and a rival assignment `a', b', c'`. If the
rival passes every pairwise product check — the checks Gram data
can run — then it is either the original assignment or its global
mirror. There is no third coherent assignment, and no incoherent
one passes. Coherence is checkable; the remaining choice is not,
because the mirror passes every product check while differing
from the original.

One scope warning, also proved: the checks have to close a cycle.
Two product checks sharing a reading (a tree) leave a scaling
freedom — scale one reading up, the others down, and both checks
still pass. It is the third check, closing the triangle, that
fixes the magnitudes and leaves only the mirror bit.

Bench reading, at toy scope only: a proposed sewing's orientation
data can be audited against Gram-predicted products, but only
cycle-closing checks pin it down, and even then exactly one
global choice survives every check. That surviving bit is the
shape of datum a scattering operator carries and Gram data
cannot supply. Nothing here proves anything about e_corr,
primes, or RH.

Scope label: elementary real arithmetic. No e_corr, no Weil
form, no RH is proved or claimed here.
-/

namespace CoherenceExactlyTwo

/-- The cycle of product checks fixes each square: `a²` is
recovered from the three pairwise products alone. -/
theorem square_from_products (a b c : ℝ) (hbc : b * c ≠ 0) :
    a ^ 2 = (a * b) * (a * c) / (b * c) := by
  rw [eq_div_iff hbc]; ring

/-- Exactly two coherent assignments. If a rival assignment of
three nonzero oriented readings passes all three pairwise
product checks, it is the original or its global mirror. -/
theorem coherent_exactly_two
    (a b c a' b' c' : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a' * b' = a * b)
    (hac : a' * c' = a * c)
    (hbc : b' * c' = b * c) :
    (a' = a ∧ b' = b ∧ c' = c)
      ∨ (a' = -a ∧ b' = -b ∧ c' = -c) := by
  have hbc0 : b * c ≠ 0 := mul_ne_zero hb hc
  -- The cycle fixes a'² = a²: multiply the two checks through a'
  -- and use the third check to swap b'c' for bc.
  have key : a' ^ 2 * (b * c) = a ^ 2 * (b * c) := by
    have h1 : a' ^ 2 * (b * c) = (a' * b') * (a' * c') := by
      rw [← hbc]; ring
    rw [h1, hab, hac]; ring
  have hsq : a' ^ 2 = a ^ 2 := mul_right_cancel₀ hbc0 key
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h | h
  · left
    refine ⟨h, ?_, ?_⟩
    · apply mul_left_cancel₀ ha (b := b') (c := b)
      rw [← hab, h]
    · apply mul_left_cancel₀ ha (b := c') (c := c)
      rw [← hac, h]
  · right
    refine ⟨h, ?_, ?_⟩
    · apply mul_left_cancel₀ ha (b := b') (c := -b)
      have : a * b' = -(a * b) := by
        rw [← hab, h]; ring
      rw [this]; ring
    · apply mul_left_cancel₀ ha (b := c') (c := -c)
      have : a * c' = -(a * c) := by
        rw [← hac, h]; ring
      rw [this]; ring

/-- The mirror passes every product check while genuinely
differing from the original: the surviving bit cannot be
settled by any product check. -/
theorem mirror_passes_every_check (a b c : ℝ) (ha : a ≠ 0) :
    (-a) * (-b) = a * b ∧ (-a) * (-c) = a * c
      ∧ (-b) * (-c) = b * c ∧ -a ≠ a := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  intro h
  apply ha
  linarith

/-- Scope warning: tree checks do not pin the assignment.
Scaling `a` by any nonzero `t` and `b, c` by `1/t` passes both
product checks through `a`. Only the cycle-closing third check
removes this freedom. -/
theorem tree_checks_leave_scale (a b c t : ℝ) (ht : t ≠ 0) :
    (t * a) * (b / t) = a * b ∧ (t * a) * (c / t) = a * c := by
  constructor <;> field_simp

/-- The record, with numbers. Readings `2, 3, 5` have products
`6, 10, 15`. Flipping one sign alone fails the first check;
the scaled rival `4, 3/2, 5/2` passes both tree checks but
fails the cycle-closing one (`15/4 ≠ 15`). -/
theorem example_checks :
    (2 : ℝ) * 3 = 6 ∧ (2 : ℝ) * 5 = 10 ∧ (3 : ℝ) * 5 = 15
      ∧ (-2 : ℝ) * 3 ≠ 6
      ∧ (4 : ℝ) * (3 / 2) = 6 ∧ (4 : ℝ) * (5 / 2) = 10
      ∧ (3 / 2 : ℝ) * (5 / 2) ≠ 15 := by
  norm_num

end CoherenceExactlyTwo

#print axioms CoherenceExactlyTwo.square_from_products
#print axioms CoherenceExactlyTwo.coherent_exactly_two
#print axioms CoherenceExactlyTwo.mirror_passes_every_check
#print axioms CoherenceExactlyTwo.tree_checks_leave_scale
#print axioms CoherenceExactlyTwo.example_checks
