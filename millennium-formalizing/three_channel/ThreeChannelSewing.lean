import Mathlib.Tactic

/-!
# Three channels: the total cannot see the pairwise sewing (toy)

Filed 2026-12-20 for Turbo audit (Millennium batch 14); not banked.

Batches 12–13 were two channels: local readings cannot compute the
sewn energy (relative phase is extra data), and one joint energy
reading recovers the in-phase component but is mirror-blind. This
file takes the next step, to three unit channels, and asks what the
*total* sewn reading knows about the *pairwise* sewing.

Negative half: almost nothing. Configuration A,
`(1,0), (1,0), (-1,0)`, and configuration B, `(1,0), (0,1), (0,-1)`,
are both triples of unit channels with exactly the same total sum
`(1,0)` — hence the same total sewn energy `1`. But their pairwise
sewing is completely different: in A the pairwise inner products are
`1, -1, -1` (two channels locked together, the third in exact
antiphase to both); in B they are `0, 0, -1` (both orthogonal to the first, in antiphase with each other).
So no function of the local norms and the total sum — or of the
total energy — computes even one pairwise inner product.

Positive half: pairwise joint readings are exactly the missing data.
For unit channels the pairwise sewn energy is `2 + 2⟨vᵢ, vⱼ⟩`, so it
recovers the pairwise inner product exactly, and the total energy is
`3 + 2` times the sum of the three pairwise inner products: the
total is one number distilled from three pairwise data, and the
distillation is many-to-one, as A and B show (`1 - 1 - 1 = 0 + 0 - 1`).

Bench reading, at toy scope only: a sewing structure for many prime
channels that supplies only the total (one global energy / norm)
cannot determine how the channels sew pairwise; the pairwise
cross-data is independent information that has to come from
somewhere — the shape of data a prime-derived scattering operator
with unitary boundary action would carry. Nothing here proves
anything about e_corr, primes, or RH.

Scope label: elementary three-channel arithmetic. No e_corr, no Weil
form, no RH is proved or claimed here.
-/

namespace ThreeChannelSewing

/-- A channel is a plane vector. -/
abbrev Channel := ℝ × ℝ

/-- Inner product of two channels. -/
def dot (u v : Channel) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Squared norm (local energy) of a channel. -/
def normSq (u : Channel) : ℝ := u.1 ^ 2 + u.2 ^ 2

/-- A channel is unit when its local energy is `1`. -/
def IsUnit (u : Channel) : Prop := normSq u = 1

/-- Pairwise sewn energy: squared norm of the sum of two channels. -/
def pairEnergy (u v : Channel) : ℝ :=
  normSq (u.1 + v.1, u.2 + v.2)

/-- Total sewn energy of three channels. -/
def totalEnergy (u v w : Channel) : ℝ :=
  normSq (u.1 + v.1 + w.1, u.2 + v.2 + w.2)

/-- For unit channels, pairwise sewn energy is `2 + 2⟨u, v⟩`:
one joint reading per pair. -/
theorem pairEnergy_eq (u v : Channel) (hu : IsUnit u) (hv : IsUnit v) :
    pairEnergy u v = 2 + 2 * dot u v := by
  simp only [pairEnergy, normSq, dot, IsUnit] at hu hv ⊢
  linear_combination hu + hv

/-- A pairwise joint reading recovers the pairwise inner product
exactly. -/
theorem dot_recovered (u v : Channel) (hu : IsUnit u) (hv : IsUnit v) :
    dot u v = (pairEnergy u v - 2) / 2 := by
  rw [pairEnergy_eq u v hu hv]; ring

/-- Total energy of three unit channels is `3 + 2` times the sum of
the three pairwise inner products: the total is a distillation of
the pairwise sewing data. -/
theorem totalEnergy_eq (u v w : Channel)
    (hu : IsUnit u) (hv : IsUnit v) (hw : IsUnit w) :
    totalEnergy u v w
      = 3 + 2 * (dot u v + dot u w + dot v w) := by
  simp only [totalEnergy, normSq, dot, IsUnit] at hu hv hw ⊢
  linear_combination hu + hv + hw

/-- Configuration A: two channels locked together, third in exact
antiphase to both. -/
def configA : Channel × Channel × Channel :=
  ((1, 0), (1, 0), (-1, 0))

/-- Configuration B: both other channels orthogonal to the first,
in antiphase with each other. -/
def configB : Channel × Channel × Channel :=
  ((1, 0), (0, 1), (0, -1))

/-- Both configurations are triples of unit channels. -/
theorem configA_unit :
    IsUnit configA.1 ∧ IsUnit configA.2.1 ∧ IsUnit configA.2.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold configA IsUnit normSq <;> norm_num

theorem configB_unit :
    IsUnit configB.1 ∧ IsUnit configB.2.1 ∧ IsUnit configB.2.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold configB IsUnit normSq <;> norm_num

/-- The two configurations have exactly the same total sum, hence
the same total sewn energy. -/
theorem same_total :
    (configA.1.1 + configA.2.1.1 + configA.2.2.1,
      configA.1.2 + configA.2.1.2 + configA.2.2.2)
    = (configB.1.1 + configB.2.1.1 + configB.2.2.1,
      configB.1.2 + configB.2.1.2 + configB.2.2.2) := by
  unfold configA configB; norm_num

theorem same_totalEnergy :
    totalEnergy configA.1 configA.2.1 configA.2.2
      = totalEnergy configB.1 configB.2.1 configB.2.2 := by
  unfold totalEnergy configA configB normSq; norm_num

/-- But the pairwise sewing is completely different: A's pairwise
inner products are `1, -1, -1`; B's are `0, 0, -1`. Their sums agree,
which is all the total energy sees. -/
theorem pairwise_differ :
    dot configA.1 configA.2.1 = 1
      ∧ dot configA.1 configA.2.2 = -1
      ∧ dot configA.2.1 configA.2.2 = -1
      ∧ dot configB.1 configB.2.1 = 0
      ∧ dot configB.1 configB.2.2 = 0
      ∧ dot configB.2.1 configB.2.2 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [configA, configB, dot]

/-- No function of the total sum computes a pairwise inner product
on unit triples: A and B have the same total but `⟨v₁, v₂⟩` is `1`
in A and `0` in B. The pairwise cross-data is independent
information. -/
theorem no_total_function_computes_pairwise :
    ¬ ∃ F : Channel → ℝ, ∀ u v w : Channel,
      IsUnit u → IsUnit v → IsUnit w →
      F (u.1 + v.1 + w.1, u.2 + v.2 + w.2) = dot u v := by
  rintro ⟨F, hF⟩
  have hA := hF configA.1 configA.2.1 configA.2.2
    configA_unit.1 configA_unit.2.1 configA_unit.2.2
  have hB := hF configB.1 configB.2.1 configB.2.2
    configB_unit.1 configB_unit.2.1 configB_unit.2.2
  rw [same_total] at hA
  rw [hA] at hB
  have := pairwise_differ
  rw [this.1, this.2.2.2.1] at hB
  norm_num at hB

end ThreeChannelSewing

#print axioms ThreeChannelSewing.pairEnergy_eq
#print axioms ThreeChannelSewing.dot_recovered
#print axioms ThreeChannelSewing.totalEnergy_eq
#print axioms ThreeChannelSewing.same_total
#print axioms ThreeChannelSewing.same_totalEnergy
#print axioms ThreeChannelSewing.pairwise_differ
#print axioms ThreeChannelSewing.no_total_function_computes_pairwise
