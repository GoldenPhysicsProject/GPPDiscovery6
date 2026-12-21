import Mathlib.Tactic

/-!
# Even all the pairwise sewing cannot fix orientation (toy)

Filed 2026-12-21 for Turbo audit (Millennium batch 15); not banked.
Batches 1–14 are audit-clean at filed toy scope, nothing banked.

Batches 12–14 climbed a ladder of readings. Local norms cannot see
relative phase (12). One joint energy reading recovers the in-phase
component but is mirror-blind (13). The total of three channels
cannot see the pairwise sewing, while pairwise joint readings
recover each pairwise inner product exactly (14). This file asks the
next question: once you *have* all the pairwise inner products — the
full Gram data — is the sewing completely fixed?

Negative half: no. Orientation survives. Configuration A,
`(1,0), (3/5,4/5), (3/5,-4/5)`, and its mirror image B,
`(1,0), (3/5,-4/5), (3/5,4/5)`, are triples of unit channels with
identical pairwise inner products, entry by entry (`3/5, 3/5, -7/25`),
and the same total. But the oriented area `det(v, w)` is `-24/25`
in A and `+24/25` in B. So no function of the Gram data computes
the orientation: reflection preserves every inner product and flips
every determinant, in general, not just in the example.

Positive half: the Gram data fixes the *size* of the orientation
exactly. The Lagrange identity
`det(u,v)² = ‖u‖²‖v‖² - ⟨u,v⟩²`
says pairwise readings determine `|det|`; the only datum they leave
free is its sign. One oriented reading — the determinant itself, the
quadrature datum of batch 13 promoted to a pair — supplies exactly
that sign and nothing more is missing.

Bench reading, at toy scope only: a sewing structure that supplies
energies and even all pairwise inner products still leaves a mirror
choice in how the channels sit relative to each other. The missing
datum is oriented, and it is exactly one sign per pair beyond the
Gram data — the shape of data a prime-derived scattering operator
with unitary boundary action would have to carry, since a unitary
carries orientation and a Gram matrix does not. Nothing here proves
anything about e_corr, primes, or RH.

Scope label: elementary three-channel arithmetic. No e_corr, no Weil
form, no RH is proved or claimed here.
-/

namespace GramCannotOrient

/-- A channel is a plane vector. -/
abbrev Channel := ℝ × ℝ

/-- Inner product of two channels. -/
def dot (u v : Channel) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Squared norm (local energy) of a channel. -/
def normSq (u : Channel) : ℝ := u.1 ^ 2 + u.2 ^ 2

/-- A channel is unit when its local energy is `1`. -/
def IsUnit (u : Channel) : Prop := normSq u = 1

/-- Oriented area of two channels: the determinant. Its sign says
which way `v` sits relative to `u` — left or right. -/
def det (u v : Channel) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Mirror reflection across the first axis. -/
def reflect (u : Channel) : Channel := (u.1, -u.2)

/-- Reflection preserves every inner product, in general. -/
theorem dot_reflect (u v : Channel) :
    dot (reflect u) (reflect v) = dot u v := by
  unfold dot reflect; ring

/-- Reflection preserves every local energy, in general. -/
theorem normSq_reflect (u : Channel) :
    normSq (reflect u) = normSq u := by
  unfold normSq reflect; ring

/-- Reflection flips every orientation, in general. -/
theorem det_reflect (u v : Channel) :
    det (reflect u) (reflect v) = -det u v := by
  unfold det reflect; ring

/-- Lagrange identity: the Gram data fixes the squared orientation.
Pairwise readings determine `|det|` exactly; only its sign is free. -/
theorem lagrange (u v : Channel) :
    det u v ^ 2 = normSq u * normSq v - dot u v ^ 2 := by
  unfold det normSq dot; ring

/-- Configuration A: two channels tilted toward each other across
the axis, one up, one down. -/
noncomputable def configA : Channel × Channel × Channel :=
  ((1, 0), (3 / 5, 4 / 5), (3 / 5, -4 / 5))

/-- Configuration B: the mirror image of A. -/
noncomputable def configB : Channel × Channel × Channel :=
  ((1, 0), (3 / 5, -4 / 5), (3 / 5, 4 / 5))

/-- B really is the reflection of A, channel by channel. -/
theorem configB_eq_reflect :
    configB = (reflect configA.1, reflect configA.2.1,
      reflect configA.2.2) := by
  unfold configA configB reflect; norm_num

/-- Both configurations are triples of unit channels. -/
theorem configA_unit :
    IsUnit configA.1 ∧ IsUnit configA.2.1 ∧ IsUnit configA.2.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold configA IsUnit normSq <;> norm_num

theorem configB_unit :
    IsUnit configB.1 ∧ IsUnit configB.2.1 ∧ IsUnit configB.2.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold configB IsUnit normSq <;> norm_num

/-- The full Gram data agree entry by entry: pairwise inner
products `3/5, 3/5, -7/25` in both configurations. -/
theorem gram_agrees :
    dot configA.1 configA.2.1 = dot configB.1 configB.2.1
      ∧ dot configA.1 configA.2.2 = dot configB.1 configB.2.2
      ∧ dot configA.2.1 configA.2.2
        = dot configB.2.1 configB.2.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [configA, configB, dot]

/-- The Gram values themselves, for the record. -/
theorem gram_values :
    dot configA.1 configA.2.1 = 3 / 5
      ∧ dot configA.1 configA.2.2 = 3 / 5
      ∧ dot configA.2.1 configA.2.2 = -7 / 25 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [configA, dot]

/-- But the orientations are opposite: `det(v, w)` is `-24/25`
in A and `+24/25` in B. Same size, as Lagrange forces
(`(24/25)² = 1 - (7/25)²`); opposite sign, as reflection forces. -/
theorem orientation_opposite :
    det configA.2.1 configA.2.2 = -24 / 25
      ∧ det configB.2.1 configB.2.2 = 24 / 25 := by
  constructor <;> norm_num [configA, configB, det]

/-- No function of the three pairwise inner products computes the
orientation on unit triples: A and B feed it identical Gram data
and demand opposite answers. The oriented sign is independent
information beyond all pairwise sewing readings. -/
theorem no_gram_function_computes_orientation :
    ¬ ∃ F : ℝ × ℝ × ℝ → ℝ, ∀ u v w : Channel,
      IsUnit u → IsUnit v → IsUnit w →
      F (dot u v, dot u w, dot v w) = det v w := by
  rintro ⟨F, hF⟩
  have hA := hF configA.1 configA.2.1 configA.2.2
    configA_unit.1 configA_unit.2.1 configA_unit.2.2
  have hB := hF configB.1 configB.2.1 configB.2.2
    configB_unit.1 configB_unit.2.1 configB_unit.2.2
  rw [← gram_agrees.1, ← gram_agrees.2.1, ← gram_agrees.2.2] at hB
  rw [hA] at hB
  rw [orientation_opposite.1, orientation_opposite.2] at hB
  norm_num at hB

end GramCannotOrient

#print axioms GramCannotOrient.dot_reflect
#print axioms GramCannotOrient.normSq_reflect
#print axioms GramCannotOrient.det_reflect
#print axioms GramCannotOrient.lagrange
#print axioms GramCannotOrient.gram_agrees
#print axioms GramCannotOrient.orientation_opposite
#print axioms GramCannotOrient.no_gram_function_computes_orientation
