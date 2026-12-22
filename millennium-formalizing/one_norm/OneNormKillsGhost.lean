import Mathlib.Tactic

/-!
# One norm reading kills the scaling ghost (toy)

Filed 2026-12-22 for Turbo audit (Millennium batch 19); not banked. Batch 18 passed Turbo's audit this afternoon, so
batches 1–18 are audit-clean at filed toy scope, nothing banked.

Batch 18 showed four product checks around a square still leave a
scaling ghost, and a diagonal check (an odd cycle) kills it. This
batch classifies that ghost exactly and names the other cheapest
repair.

The rivals passing all four square checks are exactly a
one-parameter family: scale opposite corners by `t`, the other two
by `1/t`, for some nonzero `t`. The mirror is just the point
`t = -1` inside a continuum of rivals, so square checks alone
cannot even isolate the mirror as one of two options.

One self-check — a single norm reading `a' ^ 2 = a ^ 2` at one
corner — collapses the continuum to exactly the original or its
global mirror. The same holds on a tree of three readings: two
product checks plus one norm reading leave exactly two. So the
audit rule has two cheapest forms: close an odd cycle, or anchor
one norm. Neither supplies the mirror bit itself: the mirror
passes the norm reading too.

Bench reading, at toy scope only: cross-checks alone audit
coherence up to a scaling continuum on bipartite patterns; one
norm anchor is as good as an odd cycle for killing the scale, and
the orientation bit still has to come from outside the checks.
Nothing here proves anything about e_corr, primes, or RH.

Scope label: elementary real arithmetic. No e_corr, no Weil
form, no RH is proved or claimed here.
-/

namespace OneNormKillsGhost

/-- The square ghost, classified. A rival of four nonzero readings
passes all four square product checks if and only if it is the
alternating rescaling by some nonzero `t`: opposite corners scaled
by `t`, the other two by `1/t`. -/
theorem square_rivals_are_exactly_the_ghost_family
    (a b c d a' b' c' d' : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a' * b' = a * b ∧ b' * c' = b * c
      ∧ c' * d' = c * d ∧ d' * a' = d * a)
    ↔ ∃ t : ℝ, t ≠ 0 ∧ a' = t * a ∧ b' = b / t
      ∧ c' = t * c ∧ d' = d / t := by
  constructor
  · rintro ⟨hab, hbc, hcd, -⟩
    have ha' : a' ≠ 0 := by
      intro h
      rw [h] at hab
      simp at hab
      rcases hab with h | h
      · exact ha h
      · exact hb h
    refine ⟨a' / a, div_ne_zero ha' ha, by field_simp, ?_, ?_, ?_⟩
    · -- b' = b / (a' / a), from a' * b' = a * b
      field_simp
      linarith [hab]
    · -- c' = (a' / a) * c, from b' * c' = b * c and b' above
      have hb' : b' = b / (a' / a) := by
        field_simp
        linarith [hab]
      rw [hb'] at hbc
      field_simp at hbc ⊢
      linarith [hbc]
    · -- d' = d / (a' / a), from c' * d' = c * d and c' above
      have hb' : b' = b / (a' / a) := by
        field_simp
        linarith [hab]
      have hc' : c' = (a' / a) * c := by
        rw [hb'] at hbc
        field_simp at hbc ⊢
        linarith [hbc]
      rw [hc'] at hcd
      field_simp at hcd ⊢
      linear_combination hcd
  · rintro ⟨t, ht, rfl, rfl, rfl, rfl⟩
    refine ⟨by field_simp, by field_simp,
      by field_simp, by field_simp⟩

/-- One norm reading kills the ghost on the square. Square checks
plus a single self-check `a' ^ 2 = a ^ 2` leave exactly the
original or its global mirror. -/
theorem one_norm_on_square_leaves_exactly_two
    (a b c d a' b' c' d' : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a' * b' = a * b)
    (hbc : b' * c' = b * c)
    (hcd : c' * d' = c * d)
    (hnorm : a' ^ 2 = a ^ 2) :
    (a' = a ∧ b' = b ∧ c' = c ∧ d' = d)
      ∨ (a' = -a ∧ b' = -b ∧ c' = -c ∧ d' = -d) := by
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hnorm) with h | h
  · left
    have hb' : b' = b := by
      apply mul_left_cancel₀ ha (b := b') (c := b)
      rw [← hab, h]
    have hc' : c' = c := by
      apply mul_left_cancel₀ hb (b := c') (c := c)
      rw [← hbc, hb']
    refine ⟨h, hb', hc', ?_⟩
    apply mul_left_cancel₀ hc (b := d') (c := d)
    rw [← hcd, hc']
  · right
    have hb' : b' = -b := by
      apply mul_left_cancel₀ ha (b := b') (c := -b)
      have h2 : a * b' = -(a * b) := by
        rw [← hab, h]; ring
      rw [h2]; ring
    have hc' : c' = -c := by
      apply mul_left_cancel₀ hb (b := c') (c := -c)
      have h2 : b * c' = -(b * c) := by
        rw [← hbc, hb']; ring
      rw [h2]; ring
    refine ⟨h, hb', hc', ?_⟩
    apply mul_left_cancel₀ hc (b := d') (c := -d)
    have h2 : c * d' = -(c * d) := by
      rw [← hcd, hc']; ring
    rw [h2]; ring

/-- The same repair works on a tree. Two product checks on three
readings (batch 17's scaling-ghost pattern) plus one norm reading
leave exactly the original or its global mirror: no odd cycle
needed if one norm is anchored. -/
theorem one_norm_on_tree_leaves_exactly_two
    (a b c a' b' c' : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a' * b' = a * b)
    (hbc : b' * c' = b * c)
    (hnorm : a' ^ 2 = a ^ 2) :
    (a' = a ∧ b' = b ∧ c' = c)
      ∨ (a' = -a ∧ b' = -b ∧ c' = -c) := by
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hnorm) with h | h
  · left
    have hb' : b' = b := by
      apply mul_left_cancel₀ ha (b := b') (c := b)
      rw [← hab, h]
    refine ⟨h, hb', ?_⟩
    apply mul_left_cancel₀ hb (b := c') (c := c)
    rw [← hbc, hb']
  · right
    have hb' : b' = -b := by
      apply mul_left_cancel₀ ha (b := b') (c := -b)
      have h2 : a * b' = -(a * b) := by
        rw [← hab, h]; ring
      rw [h2]; ring
    refine ⟨h, hb', ?_⟩
    apply mul_left_cancel₀ hb (b := c') (c := -c)
    have h2 : b * c' = -(b * c) := by
      rw [← hbc, hb']; ring
    rw [h2]; ring

/-- The norm reading does not supply the mirror bit: the mirror
passes every square check and the norm reading, while genuinely
differing. Scale is checkable; orientation still is not. -/
theorem mirror_passes_norm_too (a b c d : ℝ) (ha : a ≠ 0) :
    (-a) * (-b) = a * b ∧ (-b) * (-c) = b * c
      ∧ (-c) * (-d) = c * d ∧ (-d) * (-a) = d * a
      ∧ (-a) ^ 2 = a ^ 2 ∧ -a ≠ a := by
  refine ⟨by ring, by ring, by ring, by ring, by ring, ?_⟩
  intro h
  apply ha
  linarith

/-- The record, with numbers. Against readings `1, 1, 1, 1`, both
ghosts `2, 1/2, 2, 1/2` and `3, 1/3, 3, 1/3` pass all four square
checks and neither is the original or its mirror — a continuum,
not a pair — and the first ghost fails the norm reading
(`4 ≠ 1`). -/
theorem example_two_ghosts :
    (2 : ℝ) * (1 / 2) = 1 ∧ (1 / 2 : ℝ) * 2 = 1
      ∧ (2 : ℝ) * (1 / 2) = 1 ∧ (1 / 2 : ℝ) * 2 = 1
      ∧ (3 : ℝ) * (1 / 3) = 1 ∧ (1 / 3 : ℝ) * 3 = 1
      ∧ (3 : ℝ) * (1 / 3) = 1 ∧ (1 / 3 : ℝ) * 3 = 1
      ∧ (2 : ℝ) ≠ 1 ∧ (2 : ℝ) ≠ -1
      ∧ (3 : ℝ) ≠ 1 ∧ (3 : ℝ) ≠ -1 ∧ (2 : ℝ) ≠ 3
      ∧ (2 : ℝ) ^ 2 ≠ 1 := by
  norm_num

end OneNormKillsGhost

#print axioms OneNormKillsGhost.square_rivals_are_exactly_the_ghost_family
#print axioms OneNormKillsGhost.one_norm_on_square_leaves_exactly_two
#print axioms OneNormKillsGhost.one_norm_on_tree_leaves_exactly_two
#print axioms OneNormKillsGhost.mirror_passes_norm_too
#print axioms OneNormKillsGhost.example_two_ghosts
