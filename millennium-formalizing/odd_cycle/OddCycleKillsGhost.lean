import Mathlib.Tactic

/-!
# A cycle is not enough: it has to be an odd cycle (toy)

Filed 2026-12-22 for Turbo audit (Millennium batch 18); not banked. Batch 17 passed Turbo's audit this morning, so batches
1–17 are audit-clean at filed toy scope, nothing banked.

Batch 17 proved tree-shaped product checks leave a scaling ghost
and the triangle-closing check kills it, leaving exactly the
original assignment or its global mirror. The natural guess is
"any cycle of checks pins it down." That guess is false, and this
batch is the correction.

Four readings checked around a square — `ab, bc, cd, da` — still
leave a ghost: scale opposite corners up by `t` and the other two
down by `1/t`, and every check around the square still passes.
The square is bipartite, so the scaling can alternate. Add one
diagonal check `ac`, which closes two triangles, and the ghost
dies: the rival is exactly the original or its global mirror.

Bench reading, at toy scope only: auditing a sewing's orientation
data needs checks whose graph is not bipartite — an odd cycle
somewhere — not merely connected, not merely cyclic. An even
cycle of pairwise checks can pass a rival that is neither the
original nor its mirror. Nothing here proves anything about
e_corr, primes, or RH.

Scope label: elementary real arithmetic. No e_corr, no Weil
form, no RH is proved or claimed here.
-/

namespace OddCycleKillsGhost

/-- The square ghost. Scaling opposite corners of a four-cycle by
`t` and the other two by `1/t` passes every product check around
the square, for any nonzero `t`. -/
theorem square_checks_leave_ghost (a b c d t : ℝ) (ht : t ≠ 0) :
    (t * a) * (b / t) = a * b
      ∧ (b / t) * (t * c) = b * c
      ∧ (t * c) * (d / t) = c * d
      ∧ (d / t) * (t * a) = d * a := by
  refine ⟨by field_simp, by field_simp,
    by field_simp, by field_simp⟩

/-- One diagonal kills the ghost. If a rival assignment of four
nonzero readings passes the four square checks and the diagonal
check `a' * c' = a * c`, it is the original or its global mirror:
exactly two coherent assignments again. -/
theorem diagonal_leaves_exactly_two
    (a b c d a' b' c' d' : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a' * b' = a * b)
    (hbc : b' * c' = b * c)
    (hcd : c' * d' = c * d)
    (hac : a' * c' = a * c) :
    (a' = a ∧ b' = b ∧ c' = c ∧ d' = d)
      ∨ (a' = -a ∧ b' = -b ∧ c' = -c ∧ d' = -d) := by
  -- The diagonal closes the triangle a, b, c, so batch 17's
  -- argument applies to the first three readings.
  have hbc0 : b * c ≠ 0 := mul_ne_zero hb hc
  have key : a' ^ 2 * (b * c) = a ^ 2 * (b * c) := by
    have h1 : a' ^ 2 * (b * c) = (a' * b') * (a' * c') := by
      rw [← hbc]; ring
    rw [h1, hab, hac]; ring
  have hsq : a' ^ 2 = a ^ 2 := mul_right_cancel₀ hbc0 key
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h | h
  · left
    have hb' : b' = b := by
      apply mul_left_cancel₀ ha (b := b') (c := b)
      rw [← hab, h]
    have hc' : c' = c := by
      apply mul_left_cancel₀ ha (b := c') (c := c)
      rw [← hac, h]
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
      apply mul_left_cancel₀ ha (b := c') (c := -c)
      have h2 : a * c' = -(a * c) := by
        rw [← hac, h]; ring
      rw [h2]; ring
    refine ⟨h, hb', hc', ?_⟩
    apply mul_left_cancel₀ hc (b := d') (c := -d)
    have h2 : c * d' = -(c * d) := by
      rw [← hcd, hc']; ring
    rw [h2]; ring

/-- The mirror still passes every check, diagonal included, while
genuinely differing: the last bit remains unsupplied by checks. -/
theorem mirror_passes_every_check (a b c d : ℝ) (ha : a ≠ 0) :
    (-a) * (-b) = a * b ∧ (-b) * (-c) = b * c
      ∧ (-c) * (-d) = c * d ∧ (-d) * (-a) = d * a
      ∧ (-a) * (-c) = a * c ∧ -a ≠ a := by
  refine ⟨by ring, by ring, by ring, by ring, by ring, ?_⟩
  intro h
  apply ha
  linarith

/-- The record, with numbers. Against readings `1, 1, 1, 1`, the
ghost `2, 1/2, 2, 1/2` passes all four square checks, is neither
the original nor its mirror, and fails the diagonal check
(`4 ≠ 1`). -/
theorem example_ghost :
    (2 : ℝ) * (1 / 2) = 1 ∧ (1 / 2 : ℝ) * 2 = 1
      ∧ (2 : ℝ) * (1 / 2) = 1 ∧ (1 / 2 : ℝ) * 2 = 1
      ∧ (2 : ℝ) ≠ 1 ∧ (2 : ℝ) ≠ -1
      ∧ (2 : ℝ) * 2 ≠ 1 := by
  norm_num

end OddCycleKillsGhost

#print axioms OddCycleKillsGhost.square_checks_leave_ghost
#print axioms OddCycleKillsGhost.diagonal_leaves_exactly_two
#print axioms OddCycleKillsGhost.mirror_passes_every_check
#print axioms OddCycleKillsGhost.example_ghost
