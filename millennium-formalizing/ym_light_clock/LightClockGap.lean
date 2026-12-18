import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# The confined light clock (finite toy)

Turbo Spark's picture, 2026-12-17: a gluon always moves at `c`, but
confined by its own force its path is all over the place -- a light
clock whose mirrors are the other gluons. The tick is zitter: it needs
the antiphase to mark time against, and every gluon going forward is
its own antiparticle going backward.

This file formalizes that picture as an elementary toy, three facts:

1. **Antiphase makes the tick.** A forward wave plus its backward
   (antiparticle) partner is a standing wave:
   `cos(kx - ωt) + cos(kx + ωt) = 2 cos(kx) cos(ωt)`.
   Neither travelling wave alone ticks in place; the pair beats.
2. **Confinement makes the gap.** Standing modes in a box of size `L`
   (speed `c`) have frequencies `nπc/L`, `n ≥ 1`. The slowest tick is
   exactly `πc/L > 0`: a mass gap, set by the confinement radius.
   This is the glueball Compton radius read backwards, `R ~ 1/m`.
3. **No confinement, no gap.** Free travelling waves admit arbitrarily
   small positive frequencies, and the confined gap `πc/L → 0` as
   `L → ∞`. The gap is exactly the confinement, nothing else.

Filed 2026-12-17 for Turbo audit (Millennium batch 9); not banked.

Scope label: toy model of the picture, not Yang--Mills. No gauge
theory, no continuum limit, no mass gap for YM is proved or claimed.
What it certifies is the shape any real proof must reproduce: the
gap must come from a confinement length that survives the limits
(compare batch 8's uniformity obligation), and the tick needs both
phases -- forward gluon and its backward antiparticle self.
-/

namespace LightClockGap

open Filter Topology

/-- 1. Forward wave + backward antiparticle partner = standing tick. -/
theorem antiphase_standing (k x ω t : ℝ) :
    Real.cos (k * x - ω * t) + Real.cos (k * x + ω * t)
      = 2 * Real.cos (k * x) * Real.cos (ω * t) := by
  rw [Real.cos_sub, Real.cos_add]
  ring

/-- Frequencies of standing modes confined to a box of size `L`. -/
def confinedSpectrum (c L : ℝ) : Set ℝ :=
  {ω | ∃ n : ℕ, 1 ≤ n ∧ ω = n * Real.pi * c / L}

/-- 2a. Every confined tick is at least `πc/L`: the gap. -/
theorem confined_gap {c L ω : ℝ} (hc : 0 < c) (hL : 0 < L)
    (hω : ω ∈ confinedSpectrum c L) :
    Real.pi * c / L ≤ ω := by
  obtain ⟨n, hn, rfl⟩ := hω
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [div_le_div_iff_of_pos_right hL]
  calc Real.pi * c = 1 * (Real.pi * c) := by ring
    _ ≤ n * (Real.pi * c) := by
        apply mul_le_mul_of_nonneg_right hn'
        positivity
    _ = n * Real.pi * c := by ring

/-- 2b. The gap is attained (slowest tick, `n = 1`), and positive. -/
theorem gap_attained_pos {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    Real.pi * c / L ∈ confinedSpectrum c L ∧ 0 < Real.pi * c / L := by
  constructor
  · exact ⟨1, le_refl 1, by simp⟩
  · positivity

/-- Frequencies of free travelling waves: any positive frequency. -/
def freeSpectrum : Set ℝ := {ω | 0 < ω}

/-- 3a. Unconfined, there is no gap: arbitrarily slow ticks exist. -/
theorem free_no_gap {ε : ℝ} (hε : 0 < ε) :
    ∃ ω ∈ freeSpectrum, ω < ε :=
  ⟨ε / 2, by simp [freeSpectrum]; linarith, by linarith⟩

/-- 3b. Let the box grow and the gap dies: `πc/L → 0` as `L → ∞`.
The gap is the confinement length, in inverse. -/
theorem gap_vanishes_unconfined (c : ℝ) :
    Tendsto (fun L : ℝ => Real.pi * c / L) atTop (𝓝 0) := by
  simpa using tendsto_const_nhds.div_atTop tendsto_id

#print axioms antiphase_standing
#print axioms confined_gap
#print axioms gap_attained_pos
#print axioms free_no_gap
#print axioms gap_vanishes_unconfined

end LightClockGap
