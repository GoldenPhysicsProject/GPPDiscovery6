import Mathlib.Tactic

/-!
# Bounded confinement is exactly a uniform gap (finite toy)

Filed 2026-12-18 for Turbo audit (Millennium batch 10); not banked.

Batch 8 said: a gap at every fixed regulator is not enough; the gap
must survive uniformly. Batch 9 (Turbo Spark's light clock) said:
confinement in a box of size `L` gives a slowest tick `πc/L`.

This file joins the two. For a family of confinement lengths, a
uniform positive gap exists **if and only if** the lengths stay
bounded above:

1. If every `L ≤ Lmax`, every gap `πc/L` is at least `πc/Lmax > 0`.
2. If some uniform `m > 0` bounds every gap below, then every length
   satisfies `L ≤ πc/m` -- unbounded confinement kills any uniform gap.
3. Concretely, arbitrarily large boxes have arbitrarily small gaps.

Scope label: elementary toy. No Yang--Mills theory, no continuum
limit, and no mass gap is proved or claimed. It certifies the exact
obligation a real proof must land in this picture: produce a
confinement length, from the dynamics, that stays bounded while the
regulators are removed -- not merely a positive gap at each stage.
-/

namespace BoundedConfinementGap

/-- Slowest tick of light confined in a box of size `L` (batch 9). -/
noncomputable def gap (c L : ℝ) : ℝ := Real.pi * c / L

/-- 1. Bounded confinement gives a uniform gap. -/
theorem uniform_gap_of_bounded {c Lmax : ℝ} (hc : 0 < c) (hLmax : 0 < Lmax)
    {S : Set ℝ} (hpos : ∀ L ∈ S, 0 < L) (hbound : ∀ L ∈ S, L ≤ Lmax) :
    ∃ m : ℝ, 0 < m ∧ ∀ L ∈ S, m ≤ gap c L := by
  refine ⟨Real.pi * c / Lmax, by positivity, fun L hL => ?_⟩
  unfold gap
  exact div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ Real.pi * c)
    (hpos L hL) (hbound L hL)

/-- 2. A uniform gap forces the confinement lengths to stay bounded.
This is the falsifier direction: if the box can grow without bound
as regulators are removed, no uniform gap survives. -/
theorem bounded_of_uniform_gap {c : ℝ} (_hc : 0 < c)
    {S : Set ℝ} (hpos : ∀ L ∈ S, 0 < L)
    {m : ℝ} (hm : 0 < m) (hgap : ∀ L ∈ S, m ≤ gap c L) :
    ∀ L ∈ S, L ≤ Real.pi * c / m := by
  intro L hL
  have hLpos := hpos L hL
  have h := hgap L hL
  unfold gap at h
  rw [le_div_iff₀ hLpos] at h
  rw [le_div_iff₀ hm]
  calc L * m = m * L := by ring
    _ ≤ Real.pi * c := h

/-- The two directions together: in the light-clock picture,
"uniform gap" and "bounded confinement length" are the same claim. -/
theorem uniform_gap_iff_bounded {c : ℝ} (hc : 0 < c)
    {S : Set ℝ} (hpos : ∀ L ∈ S, 0 < L) :
    (∃ m : ℝ, 0 < m ∧ ∀ L ∈ S, m ≤ gap c L) ↔
    (∃ Lmax : ℝ, 0 < Lmax ∧ ∀ L ∈ S, L ≤ Lmax) := by
  constructor
  · rintro ⟨m, hm, hgap⟩
    exact ⟨Real.pi * c / m, by positivity,
      bounded_of_uniform_gap hc hpos hm hgap⟩
  · rintro ⟨Lmax, hLmax, hbound⟩
    exact uniform_gap_of_bounded hc hLmax hpos hbound

/-- 3. Arbitrarily large boxes tick arbitrarily slowly: for every
`ε > 0` there is a confinement length whose gap is below `ε`. -/
theorem arbitrarily_small_gap {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ gap c L < ε := by
  refine ⟨Real.pi * c / ε + 1, by positivity, ?_⟩
  unfold gap
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < Real.pi * c / ε + 1)]
  have h : Real.pi * c / ε * ε = Real.pi * c := by field_simp
  nlinarith [h, hε, Real.pi_pos, hc]

#print axioms uniform_gap_of_bounded
#print axioms bounded_of_uniform_gap
#print axioms uniform_gap_iff_bounded
#print axioms arbitrarily_small_gap

end BoundedConfinementGap
