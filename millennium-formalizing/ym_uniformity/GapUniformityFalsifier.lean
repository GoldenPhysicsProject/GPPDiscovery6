import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Yang-Mills gap uniformity + celestial identification falsifiers (finite toys)

Filed 2026-12-17 for Turbo audit (Millennium batch 8); not banked.

Context: the honest Yang-Mills framework leaves uniformity obligations
open -- a lattice/regularized gap `Delta(a) > 0` at each spacing `a`
does not by itself give a continuum gap; what is needed is a uniform
statement such as `liminf Delta(a) / a > 0` (in lattice units), plus a
celestial map that actually identifies the theory. This file formalizes
the two falsifier shapes, as finite/elementary toys:

1. **Pointwise gap does not imply uniform gap.** `Delta(a) = a^2` is
   positive at every `a > 0`, yet `Delta(a)/a = a -> 0`. So any proof
   that only produces a gap at each fixed regulator, with no uniform
   lower bound on the ratio, is insufficient -- the uniformity
   obligation (U2) is load-bearing, not bookkeeping.
2. **Uniform ratio bound does preserve the gap.** If `c * a <= Delta(a)`
   for some `c > 0` and all `a > 0`, then `Delta(a) > 0` everywhere and
   the ratio is bounded below by `c`: this is the shape a correct
   continuum-limit argument must land.
3. **Celestial identification obstruction (finite shadow).** A linear
   "celestial observables" map from an `n`-mode space to fewer than `n`
   observables has a nontrivial kernel: two distinct states with
   identical celestial readings. A celestial map that is to identify
   the theory must therefore be proved injective (or its kernel
   accounted for); dimension counting alone falsifies the naive claim.

Scope label: elementary toys. No Yang-Mills theory, no continuum limit,
no mass gap is proved or claimed. The content is the certificate shape
for the two open obligations in the honest framework.
-/

namespace GapUniformityFalsifier

open Filter Topology

/-- Toy gap function: positive at every spacing, ratio vanishing. -/
noncomputable def deltaToy (a : ℝ) : ℝ := a ^ 2

theorem deltaToy_pos {a : ℝ} (ha : 0 < a) : 0 < deltaToy a := by
  unfold deltaToy
  positivity

theorem deltaToy_ratio (a : ℝ) (ha : a ≠ 0) : deltaToy a / a = a := by
  unfold deltaToy
  field_simp

/-- Falsifier 1: a gap at every fixed regulator, with ratio tending to
zero -- pointwise positivity does not give a uniform continuum gap. -/
theorem pointwise_gap_not_uniform :
    (∀ a : ℝ, 0 < a → 0 < deltaToy a) ∧
    Tendsto (fun a : ℝ => deltaToy a / a) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun a ha => deltaToy_pos ha, ?_⟩
  have h : (fun a : ℝ => deltaToy a / a) =ᶠ[𝓝[>] 0] (fun a : ℝ => a) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact deltaToy_ratio a (ne_of_gt ha)
  exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' h.symm

/-- Criterion 2: a uniform ratio lower bound preserves positivity at
every spacing -- the shape the uniformity obligation must take. -/
theorem uniform_ratio_preserves_gap {Δ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ a : ℝ, 0 < a → c * a ≤ Δ a) :
    (∀ a : ℝ, 0 < a → 0 < Δ a) ∧ ∀ a : ℝ, 0 < a → c ≤ Δ a / a := by
  constructor
  · intro a ha
    exact lt_of_lt_of_le (mul_pos hc ha) (h a ha)
  · intro a ha
    rw [le_div_iff₀ ha]
    calc c * a ≤ Δ a := h a ha
    _ = Δ a := rfl

/-- Falsifier 3: fewer celestial observables than modes cannot identify
the state -- any linear celestial map into a smaller space has two
distinct states with identical readings. -/
theorem celestial_map_not_injective {n m : ℕ} (h : m < n)
    (T : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    ∃ u v : Fin n → ℝ, u ≠ v ∧ T u = T v := by
  have hker : LinearMap.ker T ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [h]
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨u, 0, hu0, ?_⟩
  rw [LinearMap.mem_ker] at hu
  rw [hu, map_zero]

#print axioms pointwise_gap_not_uniform
#print axioms uniform_ratio_preserves_gap
#print axioms celestial_map_not_injective

end GapUniformityFalsifier
