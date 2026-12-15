import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Transfer-matrix gap-ratio lemma (quadratic-form version)

Filed 2026-12-15 (Millennium batch 2) for Turbo audit; not banked.

Setting: a real inner product space `E` (finite-dimensionality is not
needed), a continuous linear operator `T : E →L[ℝ] E` which is symmetric
and positive (`0 ≤ ⟪x, T x⟫`, and `⟪x, T x⟫ ≤ ‖x‖ ^ 2`, i.e. `0 ≤ T ≤ 1`
in quadratic-form sense), and a unit vacuum vector `v` with `T v = v`.

For a mass `m`, write `c = Real.exp (-m)`. The following are equivalent:

1. **Spectral (quadratic-form) bound on `vᗮ`:**
   `∀ x, ⟪v, x⟫ = 0 → ⟪x, T x⟫ ≤ c * ‖x‖ ^ 2`.
   Together with positivity this says the quadratic form of `T` on `vᗮ`
   takes values in `[0, c]`; in finite dimensions, by the spectral
   theorem, this is `spec (T|vᗮ) ⊆ [0, e ^ (-m)]`. That last
   identification is *not* reproved here — the quadratic-form statement
   is the clean version formalized.
2. **Gap ratio bound:** `∀ x, ⟪v, x⟫ = 0 → ‖T x‖ ≤ c * ‖x‖`.
   This is `ρ := ‖T|vᗮ‖ ≤ e ^ (-m)` unwound: an operator-norm bound is
   exactly this universal statement, so no restricted operator is built.
3. **Exponential decay:** `∀ f n, ‖T^[n] f - ⟪v, f⟫ • v‖ ≤ e ^ (-(n * m)) * ‖f‖`.

The nontrivial step is (1) ⇒ (2): positivity upgrades a quadratic-form
bound to a norm bound with the *same* constant, via Cauchy–Schwarz for
the positive-semidefinite form `(x, y) ↦ ⟪x, T y⟫` (proved below by the
discriminant argument). Note this is where `0 ≤ T` is load-bearing:
for a general self-adjoint `T` a one-sided quadratic bound would not
control the norm.

Honest scope: this separates positivity from a gap, in the language of
the OS-reconstruction skeleton next door. It does not construct a
transfer matrix, a vacuum, or a gap for any actual theory; and RH's
analogue is expected gapless (see `kappa_N/`), so a uniform `m > 0`
here is the Yang–Mills-shaped conclusion, not the RH one.
-/

open scoped InnerProductSpace

namespace TransferMatrixGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : E →L[ℝ] E} {v : E}

/-- Cauchy–Schwarz for the positive-semidefinite form `(x, y) ↦ ⟪x, T y⟫`,
for symmetric positive `T`. Discriminant argument. -/
theorem psd_inner_sq_le (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (x y : E) :
    ⟪x, T y⟫_ℝ ^ 2 ≤ ⟪x, T x⟫_ℝ * ⟪y, T y⟫_ℝ := by
  have hcross : ⟪y, T x⟫_ℝ = ⟪x, T y⟫_ℝ := by
    rw [← hsym y x, real_inner_comm]
  have hexpand : ∀ t : ℝ,
      ⟪x + t • y, T (x + t • y)⟫_ℝ
        = ⟪x, T x⟫_ℝ + 2 * t * ⟪x, T y⟫_ℝ + t ^ 2 * ⟪y, T y⟫_ℝ := by
    intro t
    simp only [map_add, map_smul, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [hcross]
    ring
  set A := ⟪x, T x⟫_ℝ with hA
  set B := ⟪x, T y⟫_ℝ with hB
  set C := ⟪y, T y⟫_ℝ with hC
  have hCnn : 0 ≤ C := hpos y
  rcases eq_or_lt_of_le hCnn with hC0 | hCpos
  · -- C = 0: the affine function t ↦ A + 2tB is everywhere ≥ 0, so B = 0.
    have hB0 : B = 0 := by
      by_contra hBne
      have h := hpos (x + (-(A + 1) / (2 * B)) • y)
      rw [hexpand, ← hC0] at h
      have hterm : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by
        field_simp
      rw [hterm] at h
      simp at h
      linarith
    rw [hB0, ← hC0]
    simp
  · have h := hpos (x + (-B / C) • y)
    rw [hexpand] at h
    have hCne : C ≠ 0 := ne_of_gt hCpos
    field_simp at h
    nlinarith [h, hCpos]

/-- `T` preserves the orthogonal complement of the vacuum. -/
theorem perp_invariant (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hTv : T v = v) {x : E} (hx : ⟪v, x⟫_ℝ = 0) : ⟪v, T x⟫_ℝ = 0 := by
  rw [← hsym v x, hTv]
  exact hx

/-- Quadratic-form bound on `vᗮ` ⇒ norm (gap-ratio) bound, same constant.
Positivity is load-bearing. -/
theorem norm_le_of_quad_le (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) (hTv : T v = v) {c : ℝ} (hc : 0 ≤ c)
    (hquad : ∀ x, ⟪v, x⟫_ℝ = 0 → ⟪x, T x⟫_ℝ ≤ c * ‖x‖ ^ 2)
    {x : E} (hx : ⟪v, x⟫_ℝ = 0) : ‖T x‖ ≤ c * ‖x‖ := by
  rcases eq_or_ne (T x) 0 with hTx | hTx
  · rw [hTx]
    simp [mul_nonneg hc (norm_nonneg x)]
  have hTxperp : ⟪v, T x⟫_ℝ = 0 := perp_invariant hsym hTv hx
  have hcs := psd_inner_sq_le hsym hpos x (T x)
  have hself : ⟪x, T (T x)⟫_ℝ = ‖T x‖ ^ 2 := by
    rw [← hsym x (T x), real_inner_self_eq_norm_sq]
  rw [hself] at hcs
  have h1 : ⟪x, T x⟫_ℝ ≤ c * ‖x‖ ^ 2 := hquad x hx
  have h2 : ⟪T x, T (T x)⟫_ℝ ≤ c * ‖T x‖ ^ 2 := hquad (T x) hTxperp
  have hnn1 : 0 ≤ ⟪x, T x⟫_ℝ := hpos x
  have hnn2 : 0 ≤ ⟪T x, T (T x)⟫_ℝ := hpos (T x)
  have hprod : (‖T x‖ ^ 2) ^ 2 ≤ (c * ‖x‖ ^ 2) * (c * ‖T x‖ ^ 2) :=
    le_trans hcs (mul_le_mul h1 h2 hnn2 (le_trans hnn1 h1))
  have hTxpos : (0 : ℝ) < ‖T x‖ ^ 2 := by positivity
  have hsq : ‖T x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    have h : ‖T x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := (mul_le_mul_iff_left₀ hTxpos).mp ?_
    · exact h
    · calc ‖T x‖ ^ 2 * ‖T x‖ ^ 2 = (‖T x‖ ^ 2) ^ 2 := by ring
        _ ≤ (c * ‖x‖ ^ 2) * (c * ‖T x‖ ^ 2) := hprod
        _ = (c * ‖x‖) ^ 2 * ‖T x‖ ^ 2 := by ring
  have := abs_le_of_sq_le_sq hsq (mul_nonneg hc (norm_nonneg x))
  rwa [abs_of_nonneg (norm_nonneg _)] at this

/-- Norm (gap-ratio) bound on `vᗮ` ⇒ quadratic-form bound. -/
theorem quad_le_of_norm_le {c : ℝ}
    (hnorm : ∀ x, ⟪v, x⟫_ℝ = 0 → ‖T x‖ ≤ c * ‖x‖)
    {x : E} (hx : ⟪v, x⟫_ℝ = 0) : ⟪x, T x⟫_ℝ ≤ c * ‖x‖ ^ 2 := by
  calc ⟪x, T x⟫_ℝ ≤ ‖x‖ * ‖T x‖ := real_inner_le_norm x (T x)
    _ ≤ ‖x‖ * (c * ‖x‖) :=
        mul_le_mul_of_nonneg_left (hnorm x hx) (norm_nonneg x)
    _ = c * ‖x‖ ^ 2 := by ring

/-- Iterates fix the vacuum component: `T^[n] (x + a • v) = T^[n] x + a • v`. -/
theorem iterate_add_smul_vacuum (hTv : T v = v) (n : ℕ) (x : E) (a : ℝ) :
    T^[n] (x + a • v) = T^[n] x + a • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_smul, hTv,
      Function.iterate_succ_apply']

/-- Norm bound on `vᗮ` iterates, staying in `vᗮ`. -/
theorem iterate_norm_le (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hTv : T v = v) {c : ℝ} (hc : 0 ≤ c)
    (hnorm : ∀ x, ⟪v, x⟫_ℝ = 0 → ‖T x‖ ≤ c * ‖x‖)
    (n : ℕ) {x : E} (hx : ⟪v, x⟫_ℝ = 0) :
    ⟪v, T^[n] x⟫_ℝ = 0 ∧ ‖T^[n] x‖ ≤ c ^ n * ‖x‖ := by
  induction n with
  | zero => exact ⟨hx, by simp⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      exact perp_invariant hsym hTv ih.1
    · rw [Function.iterate_succ_apply']
      calc ‖T (T^[n] x)‖ ≤ c * ‖T^[n] x‖ := hnorm _ ih.1
        _ ≤ c * (c ^ n * ‖x‖) :=
            mul_le_mul_of_nonneg_left ih.2 hc
        _ = c ^ (n + 1) * ‖x‖ := by ring

/-- The vacuum-orthogonal part of `f` has norm at most `‖f‖` (Pythagoras). -/
theorem norm_sub_proj_le (hv : ‖v‖ = 1) (f : E) :
    ‖f - ⟪v, f⟫_ℝ • v‖ ≤ ‖f‖ := by
  have hsq : ‖f - ⟪v, f⟫_ℝ • v‖ ^ 2 = ‖f‖ ^ 2 - ⟪v, f⟫_ℝ ^ 2 := by
    have h1 : ⟪f - ⟪v, f⟫_ℝ • v, f - ⟪v, f⟫_ℝ • v⟫_ℝ
        = ‖f‖ ^ 2 - ⟪v, f⟫_ℝ ^ 2 := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, real_inner_self_eq_norm_sq, hv]
      rw [real_inner_comm f v]
      ring
    rwa [real_inner_self_eq_norm_sq] at h1
  have hle : ‖f - ⟪v, f⟫_ℝ • v‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [hsq]
    have : (0 : ℝ) ≤ ⟪v, f⟫_ℝ ^ 2 := sq_nonneg _
    linarith
  have := abs_le_of_sq_le_sq hle (norm_nonneg f)
  rwa [abs_of_nonneg (norm_nonneg _)] at this

/-- **Transfer-matrix gap-ratio lemma.** For symmetric positive `T`
(`0 ≤ T ≤ 1` in quadratic-form sense) with unit vacuum `v`, `T v = v`,
and mass `m`, the spectral/quadratic bound, the gap-ratio bound, and
exponential decay of the vacuum-orthogonal component are equivalent.
(The `T ≤ 1` hypothesis `_hle` is in fact unused: positivity plus the
bound on `vᗮ` already force everything.) -/
theorem gap_ratio_equivalence
    (hsym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ)
    (_hle : ∀ x, ⟪x, T x⟫_ℝ ≤ ‖x‖ ^ 2)
    (hv : ‖v‖ = 1) (hTv : T v = v) (m : ℝ) :
    (∀ x, ⟪v, x⟫_ℝ = 0 → ⟪x, T x⟫_ℝ ≤ Real.exp (-m) * ‖x‖ ^ 2)
      ↔ (∀ x, ⟪v, x⟫_ℝ = 0 → ‖T x‖ ≤ Real.exp (-m) * ‖x‖)
        ∧ ∀ f n, ‖T^[n] f - ⟪v, f⟫_ℝ • v‖
            ≤ Real.exp (-(n * m)) * ‖f‖ := by
  have hc : (0 : ℝ) ≤ Real.exp (-m) := (Real.exp_pos _).le
  constructor
  · intro hquad
    have hnorm : ∀ x, ⟪v, x⟫_ℝ = 0 → ‖T x‖ ≤ Real.exp (-m) * ‖x‖ :=
      fun x hx => norm_le_of_quad_le hsym hpos hTv hc hquad hx
    refine ⟨hnorm, fun f n => ?_⟩
    -- Split off the vacuum component; it is fixed by every iterate.
    set w := f - ⟪v, f⟫_ℝ • v with hw
    have hwperp : ⟪v, w⟫_ℝ = 0 := by
      simp only [hw, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hv]
      ring
    have hdecomp : T^[n] f - ⟪v, f⟫_ℝ • v = T^[n] w := by
      have hf : f = w + ⟪v, f⟫_ℝ • v := by simp [hw]
      nth_rewrite 1 [hf]
      rw [iterate_add_smul_vacuum hTv n w ⟪v, f⟫_ℝ]
      simp
    rw [hdecomp]
    have hiter := (iterate_norm_le hsym hTv hc hnorm n hwperp).2
    have hwle : ‖w‖ ≤ ‖f‖ := norm_sub_proj_le hv f
    have hexp : Real.exp (-(n * m)) = Real.exp (-m) ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
    calc ‖T^[n] w‖ ≤ Real.exp (-m) ^ n * ‖w‖ := hiter
      _ ≤ Real.exp (-m) ^ n * ‖f‖ :=
          mul_le_mul_of_nonneg_left hwle (pow_nonneg hc n)
  · rintro ⟨hnorm, -⟩
    exact fun x hx => quad_le_of_norm_le hnorm hx

/-- Decay alone (at `n = 1`, on `vᗮ`) already gives the gap-ratio bound;
so all three conditions in `gap_ratio_equivalence` are pairwise
equivalent. -/
theorem norm_le_of_decay (m : ℝ)
    (hdecay : ∀ f n, ‖T^[n] f - ⟪v, f⟫_ℝ • v‖
      ≤ Real.exp (-(n * m)) * ‖f‖)
    {x : E} (hx : ⟪v, x⟫_ℝ = 0) : ‖T x‖ ≤ Real.exp (-m) * ‖x‖ := by
  have h := hdecay x 1
  simp only [Function.iterate_one, hx, zero_smul, sub_zero] at h
  have hexp : Real.exp (-((1 : ℕ) * m)) = Real.exp (-m) := by
    push_cast
    ring_nf
  rwa [hexp] at h

#print axioms psd_inner_sq_le
#print axioms gap_ratio_equivalence
#print axioms norm_le_of_decay

end TransferMatrixGap
