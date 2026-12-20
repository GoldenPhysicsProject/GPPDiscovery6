import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Relative phase: local norms cannot fix the sewn interference (toy)

Filed 2026-12-20 for Turbo audit (Millennium batch 12); not banked.

Bench context: Daniel's recorded priority is `s = Δ` / e_corr-sewing
only, and the standing exact labels include: the Euler factor is
inserted, not derived; there is no relative-phase fixing between
distinct primes; the named missing object is a prime-derived
scattering operator with unitary boundary action. This file is the
smallest checked shadow of the middle label. It proves nothing about
e_corr, primes, or RH; it pins down, in a two-channel toy, exactly
why local data alone cannot do the sewing.

Toy: channel one carries the unit vector `(1, 0)`. Channel two
carries a unit vector at relative phase `θ`, namely
`(cos θ, sin θ)`. Each channel's local reading is its squared norm,
and both readings are `1` for every `θ`: locally, nothing changes as
`θ` varies. But the sewn object is the sum of the two channels, and
its squared norm is the interference term

  `‖(1,0) + (cos θ, sin θ)‖² = 2 + 2 cos θ`,

which ranges over the whole interval from `0` (antiphase,
`θ = π`: the channels cancel) to `4` (in phase, `θ = 0`: they
reinforce). So no function of the two local readings can compute
the sewn energy: the same local data `(1, 1)` would have to return
both `4` and `0`. Relative phase is extra data that sewing must
supply from somewhere -- in bench language, it is exactly what a
prime-derived scattering operator would have to fix, and it cannot
be read off the separate channels.

Scope label: elementary two-channel arithmetic. No e_corr, no Weil
form, no RH is proved or claimed here.
-/

namespace RelativePhaseBlindness

/-- Squared norm of channel two at relative phase `θ`: always `1`. -/
theorem local_norm_channel_two (θ : ℝ) :
    Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq θ

/-- Squared norm of the sewn sum `(1,0) + (cos θ, sin θ)`,
as the interference formula `2 + 2 cos θ`. -/
theorem sewn_energy_eq (θ : ℝ) :
    (1 + Real.cos θ) ^ 2 + Real.sin θ ^ 2 = 2 + 2 * Real.cos θ := by
  have h := Real.cos_sq_add_sin_sq θ
  nlinarith [h]

/-- In phase (`θ = 0`) the channels reinforce: sewn energy `4`,
although each local reading is `1`. -/
theorem sewn_energy_zero : (1 + Real.cos 0) ^ 2 + Real.sin 0 ^ 2 = 4 := by
  simp; norm_num

/-- In antiphase (`θ = π`) the channels cancel: sewn energy `0`,
with the same local readings `1` and `1`. -/
theorem sewn_energy_pi : (1 + Real.cos Real.pi) ^ 2 + Real.sin Real.pi ^ 2 = 0 := by
  simp

/-- The sewn energy is trapped between cancellation and full
reinforcement for every relative phase. -/
theorem sewn_energy_mem (θ : ℝ) :
    0 ≤ (1 + Real.cos θ) ^ 2 + Real.sin θ ^ 2 ∧
    (1 + Real.cos θ) ^ 2 + Real.sin θ ^ 2 ≤ 4 := by
  rw [sewn_energy_eq]
  constructor <;> nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]

/-- The blindness statement: no function of the two local squared
norms computes the sewn energy for all relative phases. The local
data is `(1, 1)` at both `θ = 0` and `θ = π`, but the sewn
energies are `4` and `0`. Sewing needs the relative phase as extra
input; it is not contained in the separate channels. -/
theorem no_local_function_computes_sewn :
    ¬ ∃ F : ℝ → ℝ → ℝ, ∀ θ : ℝ,
      F 1 (Real.cos θ ^ 2 + Real.sin θ ^ 2) =
        (1 + Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by
  rintro ⟨F, hF⟩
  have h0 := hF 0
  have hpi := hF Real.pi
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi] at h0 hpi
  norm_num at h0 hpi
  rw [h0] at hpi
  norm_num at hpi

end RelativePhaseBlindness

#print axioms RelativePhaseBlindness.local_norm_channel_two
#print axioms RelativePhaseBlindness.sewn_energy_eq
#print axioms RelativePhaseBlindness.sewn_energy_zero
#print axioms RelativePhaseBlindness.sewn_energy_pi
#print axioms RelativePhaseBlindness.sewn_energy_mem
#print axioms RelativePhaseBlindness.no_local_function_computes_sewn
