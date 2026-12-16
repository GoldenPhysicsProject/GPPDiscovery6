import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Order.Group

/-!
# OS step 3: contraction semigroup → symmetric dissipative generator

Filed 2026-12-16 for Turbo audit (Millennium batches 3-4; step 4 dense domain in batch 4); not banked.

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

/-! ## Step 4 (2026-12-16, batch 4): domain density via averaging

The averaging (Yosida-style) approximants
`avg h x = h⁻¹ • ∫ s in 0..h, T s x` lie in the generator domain for
`h > 0`, with `G (avg h x) = h⁻¹ • (T h x - x)`, and `avg h x → x` as
`h ↓ 0`. Hence the generator domain is dense. This closes the
domain-density gap named in step 3. It needs `[CompleteSpace E]`
(the Bochner integral of the orbit and commutation of `T t` with it);
in OS reconstruction `E` is the GNS Hilbert space, which is complete.
Still not proved: closedness / self-adjointness of `G` (Stone /
Hille–Yosida), and derivation of `T` itself from time translations
on the GNS space. -/

/-- Orbit of `x` extended to real time by freezing at `0` for `s ≤ 0`,
so interval integrals over `ℝ` apply. -/
noncomputable def orbit (x : E) (s : ℝ) : E :=
  S.T (Real.toNNReal s) x

theorem orbit_of_nonneg {s : ℝ} (hs : 0 ≤ s) (x : E) :
    S.orbit x s = S.T (⟨s, hs⟩ : ℝ≥0) x := by
  unfold orbit
  congr 2
  exact Real.toNNReal_of_nonneg hs

theorem orbit_zero (x : E) : S.orbit x 0 = x := by
  rw [S.orbit_of_nonneg le_rfl]
  exact S.T_zero_apply x

theorem continuous_orbit (x : E) : Continuous (S.orbit x) := by
  unfold orbit
  exact (S.strong_continuous x).comp continuous_real_toNNReal

theorem T_orbit {s : ℝ} (hs : 0 ≤ s) (t : ℝ≥0) (x : E) :
    S.T t (S.orbit x s) = S.orbit x (s + (t : ℝ)) := by
  unfold orbit
  have h : Real.toNNReal (s + (t : ℝ)) = t + Real.toNNReal s := by
    apply NNReal.eq
    have e1 : ((Real.toNNReal (s + (t : ℝ)) : ℝ≥0) : ℝ) = s + (t : ℝ) :=
      Real.coe_toNNReal _ (add_nonneg hs t.2)
    have e2 : ((Real.toNNReal s : ℝ≥0) : ℝ) = s :=
      Real.coe_toNNReal _ hs
    simp [e1, e2, add_comm]
  rw [h, S.T_add_apply]

/-- Averaging approximant `h⁻¹ ∫₀ʰ T s x ds`. -/
noncomputable def avg (h : ℝ≥0) (x : E) : E :=
  (h : ℝ)⁻¹ • ∫ s in (0 : ℝ)..(h : ℝ), S.orbit x s

variable [CompleteSpace E]

/-- Generic fact: averages of a continuous function over `[a, a+t]`
converge to the value at `a` as `t ↓ 0`. -/
theorem tendsto_average {f : ℝ → E} (hf : Continuous f) (a : ℝ) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • ∫ s in a..a + (t : ℝ), f s)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (f a)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := (Metric.continuousAt_iff.mp hf.continuousAt) (ε / 2)
    (by linarith)
  refine ⟨δ, hδ, fun {t} ht hdist => ?_⟩
  simp only [Set.mem_Ioi] at ht
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have htδ : (t : ℝ) < δ := by
    have : dist t 0 = (t : ℝ) := by
      rw [NNReal.dist_eq]; simp
    rwa [this] at hdist
  have hsub : (t : ℝ)⁻¹ • (∫ s in a..a + (t : ℝ), f s) - f a
      = (t : ℝ)⁻¹ • ∫ s in a..a + (t : ℝ), (f s - f a) := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const]
    simp [smul_sub, smul_smul, ht'.ne']
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ht')]
  calc (t : ℝ)⁻¹ * ‖∫ s in a..a + (t : ℝ), (f s - f a)‖
      ≤ (t : ℝ)⁻¹ * ((ε / 2) * |(a + (t : ℝ)) - a|) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ht'.le)
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro s hs
        rw [Set.uIoc_of_le (by linarith : a ≤ a + (t : ℝ))] at hs
        have hs1 : a ≤ s := le_of_lt hs.1
        have hs2 : s ≤ a + (t : ℝ) := hs.2
        have hdist' : dist s a < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith : (0:ℝ) ≤ s - a)]
          linarith
        have := hδ' hdist'
        rw [dist_eq_norm] at this
        exact le_of_lt this
    _ = ε / 2 := by
        rw [add_sub_cancel_left, abs_of_pos ht']
        field_simp
    _ < ε := by linarith

/-- Averaging approximants converge back to `x`. -/
theorem tendsto_avg (x : E) :
    Tendsto (fun h : ℝ≥0 => S.avg h x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 x) := by
  have h := tendsto_average (S.continuous_orbit x) 0
  rw [S.orbit_zero] at h
  simpa [avg] using h


/-- `T t` commutes with the interval integral of the orbit
(Bochner integral commutation, using completeness). -/
theorem T_integral_orbit (t : ℝ≥0) (x : E) (a b : ℝ) :
    S.T t (∫ s in a..b, S.orbit x s) = ∫ s in a..b, S.T t (S.orbit x s) := by
  unfold intervalIntegral
  rw [map_sub]
  congr 1 <;>
    exact ((S.T t).integral_comp_comm
      ((S.continuous_orbit x).integrableOn_Ioc)).symm

/-- Averaging approximants lie in the generator domain, with
`G (avg h x) = h⁻¹ • (T h x - x)`. -/
theorem memDomain_avg {h : ℝ≥0} (hh : 0 < h) (x : E) :
    S.MemDomain (S.avg h x)
      ∧ S.generator (S.avg h x) = (h : ℝ)⁻¹ • (S.T h x - x) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hquot : ∀ t : ℝ≥0, S.diffQuot (S.avg h x) t
      = (h : ℝ)⁻¹ • ((t : ℝ)⁻¹ • (∫ s in (h : ℝ)..(h : ℝ) + (t : ℝ), S.orbit x s)
          - (t : ℝ)⁻¹ • (∫ s in (0 : ℝ)..(0 : ℝ) + (t : ℝ), S.orbit x s)) := by
    intro t
    have hT : S.T t (S.avg h x)
        = (h : ℝ)⁻¹ • ∫ s in (t : ℝ)..(h : ℝ) + (t : ℝ), S.orbit x s := by
      unfold avg
      rw [map_smul, S.T_integral_orbit]
      congr 1
      trans ∫ s in (0 : ℝ)..(h : ℝ), S.orbit x (s + (t : ℝ))
      · apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le hh'.le] at hs
        exact S.T_orbit hs.1 t x
      · rw [intervalIntegral.integral_comp_add_right]
        simp
    have hdiff : S.T t (S.avg h x) - S.avg h x
        = (h : ℝ)⁻¹ • ((∫ s in (h : ℝ)..(h : ℝ) + (t : ℝ), S.orbit x s)
            - ∫ s in (0 : ℝ)..(0 : ℝ) + (t : ℝ), S.orbit x s) := by
      rw [hT]
      unfold avg
      rw [← smul_sub]
      congr 1
      have hint : ∀ a b : ℝ, IntervalIntegrable (S.orbit x) MeasureTheory.volume a b :=
        fun a b => (S.continuous_orbit x).intervalIntegrable a b
      have h1 : (∫ s in (0:ℝ)..(h:ℝ), S.orbit x s)
          + ∫ s in (h:ℝ)..(h:ℝ) + (t:ℝ), S.orbit x s
          = ∫ s in (0:ℝ)..(h:ℝ) + (t:ℝ), S.orbit x s :=
        intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
      have h2 : (∫ s in (0:ℝ)..(0:ℝ) + (t:ℝ), S.orbit x s)
          + ∫ s in (t:ℝ)..(h:ℝ) + (t:ℝ), S.orbit x s
          = ∫ s in (0:ℝ)..(h:ℝ) + (t:ℝ), S.orbit x s := by
        have := intervalIntegral.integral_add_adjacent_intervals
          (f := S.orbit x) (hint 0 (t : ℝ)) (hint (t : ℝ) ((h : ℝ) + t))
        simpa using this
      rw [sub_eq_sub_iff_add_eq_add,
        add_comm (∫ s in (t:ℝ)..(h:ℝ) + (t:ℝ), S.orbit x s), h2,
        add_comm (∫ s in (h:ℝ)..(h:ℝ) + (t:ℝ), S.orbit x s), h1]
    unfold diffQuot
    rw [hdiff]
    simp only [smul_sub, smul_smul, mul_comm ((h : ℝ)⁻¹) ((t : ℝ)⁻¹)]
  have hlim : Tendsto (S.diffQuot (S.avg h x)) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((h : ℝ)⁻¹ • (S.T h x - x))) := by
    rw [funext hquot]
    have h1 := tendsto_average (S.continuous_orbit x) (h : ℝ)
    rw [S.orbit_of_nonneg hh'.le] at h1
    have hnn : (⟨(h : ℝ), hh'.le⟩ : ℝ≥0) = h := NNReal.eq rfl
    rw [hnn] at h1
    have h2 := tendsto_average (S.continuous_orbit x) 0
    rw [S.orbit_zero] at h2
    exact (tendsto_const_nhds (x := (h : ℝ)⁻¹)).smul (h1.sub h2)
  exact ⟨⟨_, hlim⟩, S.generator_eq_of_tendsto hlim⟩

/-- On the domain, `G (avg h x) → G x` as `h ↓ 0`: the approximants
converge in graph norm. -/
theorem tendsto_generator_avg {x : E} (hx : S.MemDomain x) :
    Tendsto (fun h : ℝ≥0 => S.generator (S.avg h x))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (S.generator x)) := by
  apply Tendsto.congr' _ (S.tendsto_diffQuot_generator hx)
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [Set.mem_Ioi] at hh
  rw [(S.memDomain_avg hh x).2]
  rfl

/-- Headline step 4: the generator domain is dense. -/
theorem dense_domain : Dense {x : E | S.MemDomain x} := by
  intro x
  have hseq : Tendsto (fun n : ℕ => S.avg (Real.toNNReal ((n + 1 : ℝ)⁻¹)) x)
      atTop (𝓝 x) := by
    apply (S.tendsto_avg x).comp
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h1 : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 : Tendsto (fun n : ℕ => Real.toNNReal ((n + 1 : ℝ)⁻¹))
          atTop (𝓝 0) :=
        by simpa using tendsto_real_toNNReal h1
      exact h2
    · filter_upwards with n
      show Real.toNNReal ((n + 1 : ℝ)⁻¹) ∈ Set.Ioi 0
      simp only [Set.mem_Ioi]
      exact Real.toNNReal_pos.mpr (inv_pos.mpr (by positivity : (0 : ℝ) < n + 1))
  apply mem_closure_of_tendsto hseq
  filter_upwards with n
  exact (S.memDomain_avg (Real.toNNReal_pos.mpr (inv_pos.mpr (by positivity : (0 : ℝ) < n + 1))) x).1


end SymmetricContractionSemigroup

end OSReconstruction

#print axioms OSReconstruction.SymmetricContractionSemigroup.strong_continuous
#print axioms OSReconstruction.SymmetricContractionSemigroup.generator_symmetric
#print axioms OSReconstruction.SymmetricContractionSemigroup.generator_dissipative
#print axioms OSReconstruction.SymmetricContractionSemigroup.memDomain_T
#print axioms OSReconstruction.SymmetricContractionSemigroup.neg_generator_symmetric_positive
#print axioms OSReconstruction.SymmetricContractionSemigroup.tendsto_avg
#print axioms OSReconstruction.SymmetricContractionSemigroup.memDomain_avg
#print axioms OSReconstruction.SymmetricContractionSemigroup.tendsto_generator_avg
#print axioms OSReconstruction.SymmetricContractionSemigroup.dense_domain
