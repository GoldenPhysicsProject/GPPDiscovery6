import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Order.Group

/-!
# OS step 3: contraction semigroup → symmetric dissipative generator

Filed 2026-12-16 for Turbo audit (Millennium batch 3); not banked.

Mathlib survey (v4.35): the finite-dimensional spectral theorem for
self-adjoint operators exists (`LinearMap.IsSymmetric.diagonalization`,
`eigenvalues`, `eigenvectorBasis` in
`Mathlib/Analysis/InnerProductSpace/Spectrum.lean`), and the Banach-algebra
exponential exists (`NormedSpace.exp`). There is no Stone theorem, no
Hille–Yosida theorem, and no strongly-continuous-semigroup generator theory
in Mathlib as of v4.35. So this file formalizes the honest first piece of
the OS time-translation step by hand:

* `SymmetricContractionSemigroup E`: `T : ℝ≥0 → (E →L[ℝ] E)` with
  `T 0 = 1`, `T (s+t) = T s ∘L T t`, each `T t` symmetric and a contraction
  (`‖T t x‖ ≤ ‖x‖`), and strong continuity at `0`
  (`T t x → x` as `t ↓ 0`).
* The generator domain `MemDomain S x`: the difference quotient
  `t⁻¹ • (T t x - x)` converges as `t ↓ 0`; `generator` is its limit
  (junk value `0` off the domain), well-defined by uniqueness of limits.
* Proved: strong continuity at every `t ≥ 0` (from continuity at `0` +
  semigroup law + contraction); the generator is **symmetric** on its
  domain (`⟪G x, y⟫ = ⟪x, G y⟫`); the generator is **dissipative**
  (`⟪G x, x⟫ ≤ 0`, so `H := -G` is positive on its domain — the OS
  conclusion `H ≥ 0` at generator level); `T s` preserves the domain and
  commutes with `G`.

Honest scope / gaps: this does **not** prove the domain is dense, `G` is
closed, or `G` is self-adjoint (essential self-adjointness / Stone /
Hille–Yosida are the hard analytic content and are absent from Mathlib).
No Hamiltonian is constructed as a self-adjoint operator, no spectral
theorem in infinite dimensions, no mass gap. What is earned: the exact
definitions OS reconstruction needs, and the two formal properties
(symmetry, positivity of `-G`) that reflection positivity + contraction
give for free.
-/

open scoped RealInnerProductSpace NNReal
open Filter Topology

namespace OSReconstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A strongly continuous (at `0`) one-parameter semigroup of symmetric
contractions — the OS time-translation output `T(t) = e^{-tH}`, before
`H` is constructed. -/
structure SymmetricContractionSemigroup (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  T : ℝ≥0 → (E →L[ℝ] E)
  T_zero : T 0 = 1
  T_add : ∀ s t, T (s + t) = (T s).comp (T t)
  T_symmetric : ∀ t, (T t : E →ₗ[ℝ] E).IsSymmetric
  T_contraction : ∀ t x, ‖T t x‖ ≤ ‖x‖
  T_strong_cont_zero : ∀ x, Tendsto (fun t : ℝ≥0 => T t x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 x)

namespace SymmetricContractionSemigroup

variable (S : SymmetricContractionSemigroup E)

@[simp] theorem T_zero_apply (x : E) : S.T 0 x = x := by
  rw [S.T_zero]; rfl

theorem T_add_apply (s t : ℝ≥0) (x : E) : S.T (s + t) x = S.T s (S.T t x) := by
  rw [S.T_add]; rfl

theorem inner_T_symm (t : ℝ≥0) (x y : E) : ⟪S.T t x, y⟫ = ⟪x, S.T t y⟫ :=
  S.T_symmetric t x y

/-- Strong continuity at every time, from continuity at `0`: right
continuity via `T (t+h) x - T t x = T t (T h x - x)` and contraction;
left continuity (for `t > 0`) via `T t x - T (t-h) x = T (t-h) (T h x - x)`.
Stated as continuity of `t ↦ T t x` on `ℝ≥0`. -/
theorem strong_continuous (x : E) : Continuous fun t : ℝ≥0 => S.T t x := by
  rw [continuous_iff_continuousAt]
  intro t
  -- `u s` = truncated distance from `s` to `t`, as an element of `ℝ≥0`
  set u : ℝ≥0 → ℝ≥0 := fun s => max (s - t) (t - s) with hu
  have hu_coe : ∀ s, (u s : ℝ) = dist s t := by
    intro s
    rcases le_total s t with h | h
    · have h1 : s - t = 0 := tsub_eq_zero_of_le h
      have h2 : max (s - t) (t - s) = t - s := by rw [h1]; exact max_eq_right bot_le
      rw [hu]; simp only []
      rw [h2, NNReal.coe_sub h, NNReal.dist_eq]
      rw [abs_of_nonpos (by
        have : (s : ℝ) ≤ t := by exact_mod_cast h
        linarith)]
      ring
    · have h1 : t - s = 0 := tsub_eq_zero_of_le h
      have h2 : max (s - t) (t - s) = s - t := by rw [h1]; exact max_eq_left bot_le
      rw [hu]; simp only []
      rw [h2, NNReal.coe_sub h, NNReal.dist_eq]
      rw [abs_of_nonneg (by
        have : (t : ℝ) ≤ s := by exact_mod_cast h
        linarith)]
  have key : ∀ s : ℝ≥0, ‖S.T s x - S.T t x‖ ≤ ‖S.T (u s) x - x‖ := by
    intro s
    rcases le_total t s with h | h
    · obtain ⟨w, rfl⟩ : ∃ w : ℝ≥0, s = t + w := ⟨s - t, by
        exact (add_tsub_cancel_of_le h).symm⟩
      have huw : u (t + w) = w := by
        rw [hu]; simp only []
        have h1 : t + w - t = w := by simp
        have h2 : t - (t + w) = 0 := tsub_eq_zero_of_le (by simp)
        rw [h1, h2]; simp
      rw [huw, S.T_add_apply]
      have hsub : S.T t (S.T w x) - S.T t x = S.T t (S.T w x - x) := by
        rw [map_sub]
      rw [hsub]
      exact S.T_contraction t _
    · obtain ⟨w, rfl⟩ : ∃ w : ℝ≥0, t = s + w := ⟨t - s, by
        exact (add_tsub_cancel_of_le h).symm⟩
      have huw : u s = w := by
        rw [hu]; simp only []
        have h1 : s - (s + w) = 0 := tsub_eq_zero_of_le (by simp)
        have h2 : s + w - s = w := by simp
        rw [h1, h2]; simp
      rw [huw, S.T_add_apply]
      have hsub : S.T s x - S.T s (S.T w x) = S.T s (x - S.T w x) := by
        rw [map_sub]
      rw [hsub]
      calc ‖S.T s (x - S.T w x)‖ ≤ ‖x - S.T w x‖ := S.T_contraction s _
        _ = ‖S.T w x - x‖ := norm_sub_rev _ _
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ :=
    (Metric.tendsto_nhdsWithin_nhds).mp (S.T_strong_cont_zero x) ε hε
  refine ⟨δ, hδ, fun {s} hs => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (key s) ?_
  rcases eq_or_ne (u s) 0 with hzero | hne
  · rw [hzero, S.T_zero_apply, sub_self, norm_zero]; exact hε
  · have hmem : u s ∈ Set.Ioi (0 : ℝ≥0) := Set.mem_Ioi.mpr (pos_iff_ne_zero.mpr hne)
    have hdist : dist (u s) 0 < δ := by
      rw [NNReal.dist_eq]
      simp only [NNReal.coe_zero, sub_zero, hu_coe, abs_of_nonneg dist_nonneg]
      exact hs
    have hlt := hδ' hmem hdist
    rwa [dist_eq_norm] at hlt

/-- The difference quotient whose limit is the generator. -/
noncomputable def diffQuot (x : E) (t : ℝ≥0) : E :=
  (t : ℝ)⁻¹ • (S.T t x - x)

/-- Domain of the generator: difference quotient converges as `t ↓ 0`. -/
def MemDomain (x : E) : Prop :=
  ∃ y : E, Tendsto (S.diffQuot x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 y)

attribute [local instance] Classical.propDecidable

/-- The generator `G x = lim_{t↓0} t⁻¹ (T t x - x)`; junk value `0` off
the domain. In OS language `H = -G`. -/
noncomputable def generator (x : E) : E :=
  if h : S.MemDomain x then Classical.choose h else 0

theorem tendsto_diffQuot_generator {x : E} (hx : S.MemDomain x) :
    Tendsto (S.diffQuot x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (S.generator x)) := by
  unfold generator
  simp only [hx, dite_true]
  exact Classical.choose_spec hx

theorem generator_eq_of_tendsto {x y : E}
    (h : Tendsto (S.diffQuot x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 y)) : S.generator x = y := by
  have hx : S.MemDomain x := ⟨y, h⟩
  exact tendsto_nhds_unique (S.tendsto_diffQuot_generator hx) h

/-- The generator is symmetric on its domain — inherited from symmetry of
each `T t` by passing to the limit in the difference quotient. -/
theorem generator_symmetric {x y : E} (hx : S.MemDomain x) (hy : S.MemDomain y) :
    ⟪S.generator x, y⟫ = ⟪x, S.generator y⟫ := by
  have h1 : Tendsto (fun t : ℝ≥0 => ⟪S.diffQuot x t, y⟫) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ⟪S.generator x, y⟫) :=
    ((continuous_id.inner continuous_const).tendsto _).comp (S.tendsto_diffQuot_generator hx)
  have h2 : Tendsto (fun t : ℝ≥0 => ⟪x, S.diffQuot y t⟫) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ⟪x, S.generator y⟫) :=
    ((continuous_const.inner continuous_id).tendsto _).comp (S.tendsto_diffQuot_generator hy)
  have heq : (fun t : ℝ≥0 => ⟪S.diffQuot x t, y⟫)
      = fun t : ℝ≥0 => ⟪x, S.diffQuot y t⟫ := by
    funext t
    unfold diffQuot
    rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      S.inner_T_symm t x y]
    simp
  exact tendsto_nhds_unique h1 (heq ▸ h2)

/-- The generator is dissipative: `⟪G x, x⟫ ≤ 0`. Equivalently the OS
Hamiltonian `H = -G` is positive on its domain. Proof: contraction gives
`⟪T t x, x⟫ ≤ ‖x‖²`, so the difference quotient pairs nonpositively with
`x`; pass to the limit. -/
theorem generator_dissipative {x : E} (hx : S.MemDomain x) :
    ⟪S.generator x, x⟫ ≤ 0 := by
  have hlim : Tendsto (fun t : ℝ≥0 => ⟪S.diffQuot x t, x⟫) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ⟪S.generator x, x⟫) :=
    ((continuous_id.inner continuous_const).tendsto _).comp (S.tendsto_diffQuot_generator hx)
  apply le_of_tendsto_of_tendsto hlim tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Set.mem_Ioi] at ht
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  unfold diffQuot
  rw [inner_smul_left, inner_sub_left]
  simp only [RCLike.conj_to_real]
  have hle : ⟪S.T t x, x⟫ ≤ ‖x‖ ^ 2 := by
    calc ⟪S.T t x, x⟫ ≤ ‖S.T t x‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * ‖x‖ := by
          exact mul_le_mul_of_nonneg_right (S.T_contraction t x) (norm_nonneg x)
      _ = ‖x‖ ^ 2 := by ring
  have hxx : ⟪x, x⟫ = ‖x‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
  rw [hxx]
  have : ⟪S.T t x, x⟫ - ‖x‖ ^ 2 ≤ 0 := sub_nonpos.mpr hle
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht'.le) this

/-- `T s` preserves the generator domain and commutes with `G`:
`G (T s x) = T s (G x)`. The difference quotient at `T s x` is `T s`
applied to the difference quotient at `x`. -/
theorem memDomain_T {x : E} (hx : S.MemDomain x) (s : ℝ≥0) :
    S.MemDomain (S.T s x) ∧ S.generator (S.T s x) = S.T s (S.generator x) := by
  have hquot : ∀ t : ℝ≥0, S.diffQuot (S.T s x) t = S.T s (S.diffQuot x t) := by
    intro t
    unfold diffQuot
    rw [← S.T_add_apply t s x, add_comm t s, S.T_add_apply s t x,
      ← map_sub, map_smul]
  have hlim : Tendsto (S.diffQuot (S.T s x)) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (S.T s (S.generator x))) := by
    rw [funext hquot]
    exact ((S.T s).continuous.tendsto _).comp (S.tendsto_diffQuot_generator hx)
  exact ⟨⟨_, hlim⟩, S.generator_eq_of_tendsto hlim⟩

/-- Headline OS statement: `H := -G` is symmetric and positive on the
generator domain. (Self-adjointness is *not* claimed — see header.) -/
theorem neg_generator_symmetric_positive {x y : E}
    (hx : S.MemDomain x) (hy : S.MemDomain y) :
    ⟪-S.generator x, y⟫ = ⟪x, -S.generator y⟫ ∧ 0 ≤ ⟪-S.generator x, x⟫ := by
  constructor
  · rw [inner_neg_left, inner_neg_right, S.generator_symmetric hx hy]
  · rw [inner_neg_left]
    exact neg_nonneg.mpr (S.generator_dissipative hx)

end SymmetricContractionSemigroup

end OSReconstruction

#print axioms OSReconstruction.SymmetricContractionSemigroup.strong_continuous
#print axioms OSReconstruction.SymmetricContractionSemigroup.generator_symmetric
#print axioms OSReconstruction.SymmetricContractionSemigroup.generator_dissipative
#print axioms OSReconstruction.SymmetricContractionSemigroup.memDomain_T
#print axioms OSReconstruction.SymmetricContractionSemigroup.neg_generator_symmetric_positive
