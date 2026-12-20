import Mathlib.Tactic

/-!
# Quadrature: what one joint reading fixes, and what it cannot (toy)

Filed 2026-12-20 for Turbo audit (Millennium batch 13); not banked.

Batch 12 proved the negative half of the sewing picture: local
readings of two channels cannot compute the sewn energy, because the
relative phase is extra data. This file is the positive half, in the
same two-channel toy. Channel one is `(1, 0)`; channel two is a unit
vector `(c, s)` with `c ^ 2 + s ^ 2 = 1` (think `c = cos θ`,
`s = sin θ`).

One *joint* reading — the sewn energy `E = (1 + c) ^ 2 + s ^ 2` —
already fixes the in-phase component exactly: `c = (E - 2) / 2`.
But it cannot fix the sign of `s`: the mirror pair `(c, s)` and
`(c, -s)` sew to the same energy. Energy is mirror-blind. The
missing datum is oriented: a quadrature reading, the inner product
of channel two against channel one turned by a quarter turn,
`(0, 1) · (c, s) = s`. The pair `(E, s)` then determines `(c, s)`
completely. The mirror ambiguity also vanishes exactly at the two
endpoints: `E = 0` forces `(c, s) = (-1, 0)` (antiphase, total
cancellation) and `E = 4` forces `(c, s) = (1, 0)` (in phase, full
reinforcement).

Bench reading, at toy scope only: a sewing structure that supplies
only energies (norms of sums) still leaves a mirror ambiguity in
every relative phase; fixing phases needs oriented cross-data, not
just magnitudes. That is the shape a prime-derived scattering
operator with unitary boundary action would have to supply. Nothing
here proves anything about e_corr, primes, or RH.

Scope label: elementary two-channel arithmetic. No e_corr, no Weil
form, no RH is proved or claimed here.
-/

namespace QuadratureFixesPhase

/-- Sewn energy of channel one `(1, 0)` with channel two `(c, s)`:
the squared norm of the sum. -/
def sewnEnergy (c s : ℝ) : ℝ := (1 + c) ^ 2 + s ^ 2

/-- Quadrature reading: inner product of channel two `(c, s)` against
channel one turned by a quarter turn, `(0, 1)`. -/
def quadrature (_c s : ℝ) : ℝ := s

/-- For a unit channel two, sewn energy is `2 + 2c`: only the
in-phase component enters. -/
theorem sewnEnergy_eq (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    sewnEnergy c s = 2 + 2 * c := by
  unfold sewnEnergy
  nlinarith [h]

/-- One joint reading recovers the in-phase component exactly. -/
theorem cos_recovered (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    c = (sewnEnergy c s - 2) / 2 := by
  rw [sewnEnergy_eq c s h]; ring

/-- Energy is mirror-blind: `(c, s)` and its mirror `(c, -s)` sew
to the same energy, unit or not. -/
theorem sewnEnergy_mirror (c s : ℝ) :
    sewnEnergy c (-s) = sewnEnergy c s := by
  unfold sewnEnergy; ring

/-- The mirror ambiguity is real: at `(0, 1)` and `(0, -1)` both
channels are unit, both sewn energies are `2`, but the quadrature
readings are `1` and `-1`. No function of sewn energy alone
computes the quadrature component on unit channels. -/
theorem no_energy_function_computes_quadrature :
    ¬ ∃ F : ℝ → ℝ, ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
      F (sewnEnergy c s) = quadrature c s := by
  rintro ⟨F, hF⟩
  have h1 := hF 0 1 (by norm_num)
  have h2 := hF 0 (-1) (by norm_num)
  unfold sewnEnergy quadrature at h1 h2
  norm_num at h1 h2
  linarith

/-- The pair (sewn energy, quadrature) determines a unit channel
two completely: equal readings force equal components. -/
theorem readings_determine (c₁ s₁ c₂ s₂ : ℝ)
    (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hE : sewnEnergy c₁ s₁ = sewnEnergy c₂ s₂)
    (hQ : quadrature c₁ s₁ = quadrature c₂ s₂) :
    c₁ = c₂ ∧ s₁ = s₂ := by
  constructor
  · have e1 := cos_recovered c₁ s₁ h₁
    have e2 := cos_recovered c₂ s₂ h₂
    rw [hE] at e1
    linarith
  · exact hQ

/-- Antiphase endpoint: sewn energy `0` on a unit channel forces
`(c, s) = (-1, 0)` — total cancellation, no mirror ambiguity. -/
theorem antiphase_unique (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1)
    (hE : sewnEnergy c s = 0) : c = -1 ∧ s = 0 := by
  rw [sewnEnergy_eq c s h] at hE
  have hc : c = -1 := by linarith
  refine ⟨hc, ?_⟩
  rw [hc] at h
  nlinarith [sq_nonneg s]

/-- In-phase endpoint: sewn energy `4` on a unit channel forces
`(c, s) = (1, 0)` — full reinforcement, no mirror ambiguity. -/
theorem inphase_unique (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1)
    (hE : sewnEnergy c s = 4) : c = 1 ∧ s = 0 := by
  rw [sewnEnergy_eq c s h] at hE
  have hc : c = 1 := by linarith
  refine ⟨hc, ?_⟩
  rw [hc] at h
  nlinarith [sq_nonneg s]

end QuadratureFixesPhase

#print axioms QuadratureFixesPhase.sewnEnergy_eq
#print axioms QuadratureFixesPhase.cos_recovered
#print axioms QuadratureFixesPhase.sewnEnergy_mirror
#print axioms QuadratureFixesPhase.no_energy_function_computes_quadrature
#print axioms QuadratureFixesPhase.readings_determine
#print axioms QuadratureFixesPhase.antiphase_unique
#print axioms QuadratureFixesPhase.inphase_unique
