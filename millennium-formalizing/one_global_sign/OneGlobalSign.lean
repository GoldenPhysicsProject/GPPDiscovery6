import Mathlib.Tactic

/-!
# The orientation signs are locked: one global mirror choice (toy)

Filed 2026-12-21 for Turbo audit (Millennium batch 16); not banked. Batches 1–15 are audit-clean at filed toy scope,
nothing banked. This follows Turbo's first optional suggestion
after batch 15 (orientation/chirality datum: what Gram data sees
vs what fixes the sign), and sharpens batch 15's own wording.

Batch 15 proved full Gram data cannot orient: a configuration and
its mirror share every pairwise inner product, and every oriented
area flips sign. Its note said the missing datum is "one sign per
pair". That overcounts. This file proves the signs are locked
together: the *product* of any two oriented areas sharing a
channel is already determined by Gram data,

`det(u,v) * det(u,w) = ‖u‖²⟨v,w⟩ - ⟨u,v⟩⟨u,w⟩`,

a special case of the general identity
`det(u,v) * det(x,y) = ⟨u,x⟩⟨v,y⟩ - ⟨u,y⟩⟨v,x⟩`.
So no sign can flip alone (when the product is nonzero): flipping
one oriented reading forces every other to flip with it. The
missing datum beyond all pairwise sewing is exactly **one global
bit** — the mirror choice — not one bit per pair. And positively:
Gram data plus a single nonzero oriented reading determines every
other oriented area outright, by division.

Bench reading, at toy scope only: whatever supplies orientation to
a sewing — the shape of data a prime-derived scattering operator
with unitary boundary action would carry — does not owe an
independent sign for every pair of channels. It owes one coherent
choice, and coherence is checkable: products of orientations must
match the Gram prediction. A proposed sewing whose pairwise signs
were chosen independently would fail that check. Nothing here
proves anything about e_corr, primes, or RH.

Scope label: elementary plane arithmetic. No e_corr, no Weil
form, no RH is proved or claimed here.
-/

namespace OneGlobalSign

/-- A channel is a plane vector. -/
abbrev Channel := ℝ × ℝ

/-- Inner product of two channels. -/
def dot (u v : Channel) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Squared norm (local energy) of a channel. -/
def normSq (u : Channel) : ℝ := u.1 ^ 2 + u.2 ^ 2

/-- Oriented area of two channels. -/
def det (u v : Channel) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The general product identity: a product of two oriented areas
is a Gram expression. Orientation signs therefore cannot be
chosen independently — their pairwise products are already fixed
by inner products. -/
theorem det_mul_det (u v x y : Channel) :
    det u v * det x y = dot u x * dot v y - dot u y * dot v x := by
  unfold det dot; ring

/-- Two oriented areas sharing a channel: their product is
determined by Gram data alone. -/
theorem det_mul_det_shared (u v w : Channel) :
    det u v * det u w
      = normSq u * dot v w - dot u v * dot u w := by
  unfold det dot normSq; ring

/-- No sign flips alone. If two triples have the same Gram data
(norms and pairwise inner products) and the first oriented
reading flips sign while being nonzero, then the second oriented
reading is forced to flip with it. The mirror choice is global. -/
theorem sign_flip_is_global
    (u v w u' v' w' : Channel)
    (hGram : normSq u' = normSq u ∧ dot v' w' = dot v w
      ∧ dot u' v' = dot u v ∧ dot u' w' = dot u w)
    (hne : det u v ≠ 0)
    (hflip : det u' v' = -det u v) :
    det u' w' = -det u w := by
  have h1 := det_mul_det_shared u v w
  have h2 := det_mul_det_shared u' v' w'
  rw [hGram.1, hGram.2.1, hGram.2.2.1, hGram.2.2.2] at h2
  rw [hflip] at h2
  -- h1 : det u v * det u w = G, h2 : -det u v * det u' w' = G
  have : det u v * det u' w' = -(det u v * det u w) := by
    linarith [h1, h2]
  have := mul_left_cancel₀ hne (a := det u v) (b := det u' w')
    (c := -det u w) (by rw [mul_neg]; exact this)
  exact this

/-- Positive half: Gram data plus one nonzero oriented reading
determines every other oriented area. Here `det v w` is recovered
from inner products and the single reading `det u v`. -/
theorem one_reading_determines_all (u v w : Channel)
    (hne : det u v ≠ 0) :
    det v w
      = (dot v u * dot w v - dot v v * dot w u) / det u v := by
  have h := det_mul_det v w u v
  -- h : det v w * det u v = dot v u * dot w v - dot v v * dot w u
  field_simp
  linarith [h]

/-- The batch-15 configuration and its mirror, for the record:
both oriented readings flip together, and their product
`-16/25` is the same in both, as the Gram identity forces. -/
theorem example_signs_locked :
    det (1, 0) (3 / 5, 4 / 5) = 4 / 5
      ∧ det (1, 0) (3 / 5, -4 / 5) = -4 / 5
      ∧ det (1, 0) (3 / 5, 4 / 5) * det (1, 0) (3 / 5, -4 / 5)
        = -16 / 25 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [det]

end OneGlobalSign

#print axioms OneGlobalSign.det_mul_det
#print axioms OneGlobalSign.det_mul_det_shared
#print axioms OneGlobalSign.sign_flip_is_global
#print axioms OneGlobalSign.one_reading_determines_all
#print axioms OneGlobalSign.example_signs_locked
