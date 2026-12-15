import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Osterwalder–Schrader reconstruction skeleton (abstract GNS step)

2026-12-15. Filed for Turbo audit; not banked.

What is formalized here, honestly:

* An abstract reflection-positive state: an algebra `A` over an `RCLike` field `𝕜`,
  a reflection involution `θ` (conjugate-linear, anti-multiplicative), and a linear
  functional `ω` with `ω (θ a) = conj (ω a)` and reflection positivity
  `0 ≤ re (ω (θ a * a))`.
* The sesquilinear form `B a b = ω (θ a * b)` is a positive-semidefinite inner
  product in Mathlib's sense: a `PreInnerProductSpace.Core 𝕜 A`.
* The null space `{a | B a a = 0}` is a submodule and equals the radical
  `{a | ∀ b, B a b = 0}` (Cauchy–Schwarz, from Mathlib's Core API).
* Mathlib's `InnerProductSpace.ofCore` turns `A` into a seminormed inner product
  space; its separation quotient (quotient by inseparability = quotient by the
  null space, proved below) is a normed inner product space (pre-Hilbert space);
  its uniform-space completion is a complete inner product space, i.e. a Hilbert
  space in Mathlib's `HilbertSpace` sense.

Step 2 (batch 2, same day): vacuum `Ω = [1]` (unit under explicit hypothesis
`ω 1 = 1`), cyclicity, algebraic `*-representation` by left multiplication on
the quotient (no boundedness hypothesis), and bounded extension to the
completion under the explicit hypothesis `IsBoundedLeftMul`.

What is NOT here (see README.md): Euclidean covariance, locality, cluster
decomposition, the Hamiltonian / time-translation semigroup, spectral
condition, mass gap. This is only the GNS Hilbert-space step of OS
reconstruction, at the abstract-algebra level — no Schwinger functions.
-/

noncomputable section

open RCLike
open scoped ComplexConjugate

namespace OSReconstruction

variable {𝕜 A : Type*} [RCLike 𝕜] [Ring A] [Algebra 𝕜 A]

/-- Abstract reflection-positive state data.

`θ` is Euclidean time reflection at the algebra level: conjugate-linear,
anti-multiplicative, involutive. `ω` is the (Euclidean) expectation functional.
Reflection positivity is `pos`. -/
structure ReflectionPositiveState (𝕜 A : Type*) [RCLike 𝕜] [Ring A] [Algebra 𝕜 A] where
  /-- Euclidean time reflection. -/
  θ : A → A
  /-- Expectation functional. -/
  ω : A →ₗ[𝕜] 𝕜
  θ_add : ∀ a b, θ (a + b) = θ a + θ b
  θ_smul : ∀ (r : 𝕜) (a : A), θ (r • a) = (conj r) • θ a
  θ_mul : ∀ a b, θ (a * b) = θ b * θ a
  θ_θ : ∀ a, θ (θ a) = a
  ω_θ : ∀ a, ω (θ a) = conj (ω a)
  /-- Reflection positivity. -/
  pos : ∀ a, 0 ≤ re (ω (θ a * a))

namespace ReflectionPositiveState

variable (S : ReflectionPositiveState 𝕜 A)

/-- The GNS sesquilinear form `B a b = ω (θ a * b)`. -/
def form (a b : A) : 𝕜 := S.ω (S.θ a * b)

theorem form_add_left (a b c : A) : S.form (a + b) c = S.form a c + S.form b c := by
  simp [form, S.θ_add, add_mul, map_add]

theorem form_smul_left (r : 𝕜) (a b : A) : S.form (r • a) b = conj r * S.form a b := by
  simp [form, S.θ_smul]

theorem form_add_right (a b c : A) : S.form a (b + c) = S.form a b + S.form a c := by
  simp [form, mul_add, map_add]

theorem form_smul_right (r : 𝕜) (a b : A) : S.form a (r • b) = r * S.form a b := by
  simp [form]

/-- Hermitian symmetry, using `ω_θ` and anti-multiplicativity of `θ`. -/
theorem conj_form (a b : A) : conj (S.form b a) = S.form a b := by
  have h : conj (S.form b a) = S.ω (S.θ (S.θ b * a)) := by
    simp [form, ← S.ω_θ]
  rw [h, S.θ_mul, S.θ_θ]
  rfl

theorem re_form_self_nonneg (a : A) : 0 ≤ re (S.form a a) := S.pos a

/-- The reflection-positive form is a positive-semidefinite inner product:
Mathlib's `PreInnerProductSpace.Core`. This is the GNS form. -/
@[instance_reducible]
def toPreInnerCore : PreInnerProductSpace.Core 𝕜 A where
  inner := S.form
  conj_inner_symm := S.conj_form
  re_inner_nonneg := S.re_form_self_nonneg
  add_left := S.form_add_left
  smul_left := fun a b r => S.form_smul_left r a b

/-- Cauchy–Schwarz for the GNS form, inherited from Mathlib's Core API. -/
theorem cauchy_schwarz (a b : A) :
    ‖S.form a b‖ * ‖S.form b a‖ ≤ re (S.form a a) * re (S.form b b) := by
  letI : PreInnerProductSpace.Core 𝕜 A := S.toPreInnerCore
  exact InnerProductSpace.Core.inner_mul_inner_self_le a b

/-- A null vector is orthogonal to everything (Cauchy–Schwarz). -/
theorem form_eq_zero_of_self_eq_zero {a : A} (ha : S.form a a = 0) (b : A) :
    S.form a b = 0 := by
  have h := S.cauchy_schwarz a b
  rw [ha] at h
  simp only [map_zero, zero_mul] at h
  have hnorm : ‖S.form a b‖ * ‖S.form b a‖ = 0 :=
    le_antisymm h (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rcases mul_eq_zero.mp hnorm with h1 | h1
  · exact norm_eq_zero.mp h1
  · -- ‖form b a‖ = 0, and form a b = conj (form b a)
    have : S.form b a = 0 := norm_eq_zero.mp h1
    have hc := S.conj_form a b
    rw [this] at hc
    simpa using hc.symm

/-- The null space of the GNS form, as a submodule. -/
def nullSubmodule : Submodule 𝕜 A where
  carrier := {a | S.form a a = 0}
  add_mem' := by
    intro a b ha hb
    -- Via the radical characterization would be circular; prove directly:
    -- form (a+b) (a+b) expands, and cross terms vanish by Cauchy–Schwarz.
    have hab : S.form a b = 0 := S.form_eq_zero_of_self_eq_zero ha b
    have hba : S.form b a = 0 := S.form_eq_zero_of_self_eq_zero hb a
    have ha' : S.form a a = 0 := ha
    have hb' : S.form b b = 0 := hb
    simp [S.form_add_left, S.form_add_right, ha', hb', hab, hba]
  zero_mem' := by simp [form]
  smul_mem' := by
    intro r a ha
    have ha' : S.form a a = 0 := ha
    simp [S.form_smul_left, S.form_smul_right, ha']

theorem mem_nullSubmodule_iff {a : A} : a ∈ S.nullSubmodule ↔ S.form a a = 0 :=
  Iff.rfl

/-- Null space = radical of the form. -/
theorem mem_nullSubmodule_iff_forall {a : A} :
    a ∈ S.nullSubmodule ↔ ∀ b, S.form a b = 0 :=
  ⟨fun ha b => S.form_eq_zero_of_self_eq_zero ha b,
   fun h => h a⟩

end ReflectionPositiveState

/-! ## Seminormed structure, separation quotient, completion

We now install, as *local* instances (never global: `A` may carry other
structures), the seminorm from the GNS form and run Mathlib's
separation-quotient + completion machinery. -/

variable (S : ReflectionPositiveState 𝕜 A)

/-- `A` with the GNS seminorm. -/
@[reducible] def gnsSeminormed : SeminormedAddCommGroup A :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup 𝕜 A _ _ _ S.toPreInnerCore

/-- `A` as a (seminormed) inner product space for the GNS form. -/
@[reducible] def gnsInnerProductSpace :
    letI := gnsSeminormed S; InnerProductSpace 𝕜 A :=
  letI : PreInnerProductSpace.Core 𝕜 A := S.toPreInnerCore
  InnerProductSpace.ofCore S.toPreInnerCore

/-- The pre-Hilbert space is the separation quotient of `A` by the GNS
seminorm; Mathlib gives it a normed inner product space structure.
Stated with explicit `letI` so instance search sees the GNS structures. -/
def preHilbert_innerProductSpace :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    InnerProductSpace 𝕜 (SeparationQuotient A) :=
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  inferInstance

/-- The GNS Hilbert space: completion of the pre-Hilbert space is a
complete inner product space, i.e. a Hilbert space in Mathlib's sense. -/
def hilbertSpace_completion :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    HilbertSpace 𝕜 (UniformSpace.Completion (SeparationQuotient A)) :=
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  ⟨⟩

/-- `form a a = 0 ↔ re (form a a) = 0`, since `form a a` is real. -/
theorem form_self_eq_zero_iff_re {a : A} :
    S.form a a = 0 ↔ re (S.form a a) = 0 := by
  constructor
  · intro h; rw [h]; simp
  · intro h
    have him : im (S.form a a) = 0 := by
      have hc := S.conj_form a a
      have := congrArg im hc
      simp only [conj_im] at this
      linarith
    exact RCLike.ext (by simpa using h) (by simpa using him)

/-- The canonical map `A → PreHilbert S` has kernel exactly the null space:
two algebra elements have the same image iff their difference is null
for the GNS form. -/
theorem separationQuotient_mk_eq_mk_iff (a b : A) :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    (SeparationQuotient.mk a = SeparationQuotient.mk b) ↔ a - b ∈ S.nullSubmodule := by
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, dist_eq_norm]
  have hnorm : ‖a - b‖ ^ 2 = re (S.form (a - b) (a - b)) :=
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) (a - b)
  constructor
  · intro h
    rw [h] at hnorm
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hnorm
    exact (form_self_eq_zero_iff_re S).mpr hnorm.symm
  · intro h
    have hform : S.form (a - b) (a - b) = 0 := h
    rw [hform] at hnorm
    simp only [map_zero] at hnorm
    exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp hnorm

/-! ## Step 2: vacuum, cyclicity, left-multiplication representation

Added 2026-12-15 (local scratch). `θ 1 = 1` is *proved* from involution +
anti-multiplicativity, not assumed. The vacuum normalization `ω 1 = 1` is an
explicit hypothesis where used. Left multiplication descends to the
pre-Hilbert quotient unconditionally (null space is a left ideal, by
Cauchy–Schwarz via the radical characterization), giving an algebraic
`*-representation` with `θ a` as adjoint of `a`, and the vacuum is cyclic
for it. Boundedness of left multiplication is NOT automatic for a general
reflection-positive state (unbounded `*-algebras`, e.g. CCR-type examples,
are the standard obstruction; not formalized here), so it is stated as the
explicit hypothesis `IsBoundedLeftMul`; under it the representation extends
to a bounded operator on the Hilbert-space completion with norm `≤ C`. -/

namespace ReflectionPositiveState

variable (S : ReflectionPositiveState 𝕜 A)

/-- `θ 1 = 1` follows from involution and anti-multiplicativity alone:
`x = θ (θ x * 1) = θ 1 * x` for all `x`, and `x = 1` gives the claim. -/
theorem θ_one : S.θ 1 = 1 := by
  have h : ∀ x : A, x = S.θ 1 * x := by
    intro x
    have h2 := S.θ_mul (S.θ x) 1
    rw [mul_one, S.θ_θ] at h2
    exact h2
  have h1 := h 1
  rw [mul_one] at h1
  exact h1.symm

theorem form_one_left (a : A) : S.form 1 a = S.ω a := by
  simp [form, S.θ_one]

theorem form_one_right (a : A) : S.form a 1 = conj (S.ω a) := by
  simp [form, ← S.ω_θ]

/-- The null space is a left ideal: if `b` is null then `a * b` is null,
since `form (a*b) (a*b) = form b (θ a * a * b)` and null vectors are
orthogonal to everything. This is why left multiplication descends to the
GNS quotient with no boundedness hypothesis. -/
theorem null_left_ideal {a b : A} (hb : b ∈ S.nullSubmodule) :
    a * b ∈ S.nullSubmodule := by
  have h : S.form (a * b) (a * b) = S.form b (S.θ a * a * b) := by
    simp [form, S.θ_mul, mul_assoc]
  rw [mem_nullSubmodule_iff, h]
  exact S.form_eq_zero_of_self_eq_zero hb _

/-- Adjoint identity at the form level: `θ a` is the adjoint of left
multiplication by `a`. -/
theorem form_leftMul_adjoint (a b c : A) :
    S.form (a * b) c = S.form b (S.θ a * c) := by
  simp [form, S.θ_mul, mul_assoc]

/-- Explicit boundedness hypothesis for left multiplication by `a`:
`‖a * b‖² ≤ C² ‖b‖²` in the GNS seminorm, stated at the form level.
This does not follow from reflection positivity alone. -/
def IsBoundedLeftMul (a : A) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ b : A, re (S.form (a * b) (a * b)) ≤ C ^ 2 * re (S.form b b)

end ReflectionPositiveState

variable (S : ReflectionPositiveState 𝕜 A)

/-- The vacuum vector `Ω = [1]` in the pre-Hilbert space. -/
def vacuum :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    SeparationQuotient A :=
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  SeparationQuotient.mk 1

/-- Left multiplication by `a`, descended to the pre-Hilbert quotient.
Well-defined because the null space is a left ideal. No boundedness
is assumed or concluded here. -/
def rep (a : A) :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    SeparationQuotient A →ₗ[𝕜] SeparationQuotient A :=
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  { toFun := SeparationQuotient.lift (fun b => SeparationQuotient.mk (a * b)) (by
      intro x y hxy
      rw [← SeparationQuotient.mk_eq_mk] at hxy
      rw [separationQuotient_mk_eq_mk_iff] at hxy ⊢
      have : a * x - a * y = a * (x - y) := by rw [mul_sub]
      rw [this]
      exact S.null_left_ideal hxy)
    map_add' := by
      intro x y
      obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
      obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
      simp [← SeparationQuotient.mk_add, SeparationQuotient.lift_mk, mul_add]
    map_smul' := by
      intro r x
      obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
      simp [← SeparationQuotient.mk_smul, SeparationQuotient.lift_mk, mul_smul_comm] }

theorem rep_mk (a b : A) :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    rep S a (SeparationQuotient.mk b) = SeparationQuotient.mk (a * b) := by
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  rfl

theorem rep_one :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    rep S 1 = LinearMap.id := by
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  ext x
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  simp [rep_mk]

theorem rep_mul (a b : A) :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    rep S (a * b) = (rep S a).comp (rep S b) := by
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  ext x
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  simp [rep_mk, mul_assoc]

theorem rep_add (a b : A) :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    rep S (a + b) = rep S a + rep S b := by
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  ext x
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  simp [rep_mk, add_mul]

/-- `θ a` is the adjoint of `rep a` on the pre-Hilbert space. -/
theorem inner_rep_adjoint (a : A)
    (x y : letI := gnsSeminormed S
           letI := gnsInnerProductSpace S
           SeparationQuotient A) :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    @inner 𝕜 _ _ (rep S a x) y = @inner 𝕜 _ _ x (rep S (S.θ a) y) := by
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
  rw [rep_mk, rep_mk, SeparationQuotient.inner_mk_mk, SeparationQuotient.inner_mk_mk]
  exact S.form_leftMul_adjoint a x y

/-- Vacuum normalization: if `ω 1 = 1` then `‖Ω‖ = 1`. -/
theorem norm_vacuum (hω : S.ω 1 = 1) :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    ‖vacuum S‖ = 1 := by
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  have hnorm : ‖vacuum S‖ ^ 2 = re (S.form 1 1) := by
    rw [show vacuum S = SeparationQuotient.mk (1 : A) from rfl,
      SeparationQuotient.norm_mk]
    exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) (1 : A)
  rw [S.form_one_left, hω] at hnorm
  simp only [RCLike.one_re] at hnorm
  have hnn := norm_nonneg (vacuum S)
  nlinarith [hnorm, hnn, sq_nonneg (‖vacuum S‖ - 1)]

/-- The vacuum reads off the state: `⟪Ω, [a]⟫ = ω a`. -/
theorem inner_vacuum_mk (a : A) :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    @inner 𝕜 _ _ (vacuum S) (SeparationQuotient.mk a) = S.ω a := by
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  rw [show vacuum S = SeparationQuotient.mk (1 : A) from rfl,
    SeparationQuotient.inner_mk_mk]
  exact S.form_one_left a

/-- Cyclicity: the orbit of the vacuum under the (algebraic) representation
is the whole pre-Hilbert space, since `rep a Ω = [a]` and `mk` is surjective. -/
theorem rep_vacuum (a : A) :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    rep S a (vacuum S) = SeparationQuotient.mk a := by
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  rw [show vacuum S = SeparationQuotient.mk (1 : A) from rfl, rep_mk, mul_one]

theorem vacuum_cyclic
    (x : letI := gnsSeminormed S
         letI := gnsInnerProductSpace S
         SeparationQuotient A) :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    ∃ a : A, rep S a (vacuum S) = x := by
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk x
  exact ⟨a, rep_vacuum S a⟩

/-- Boundedness hypothesis gives the seminorm bound on `A`. -/
theorem norm_leftMul_le_of_isBounded {a : A} {C : ℝ}
    (h : S.IsBoundedLeftMul a C) (b : A) :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    ‖a * b‖ ≤ C * ‖b‖ := by
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  have h1 : ‖a * b‖ ^ 2 = re (S.form (a * b) (a * b)) :=
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) (a * b)
  have h2 : ‖b‖ ^ 2 = re (S.form b b) :=
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) b
  have hsq : ‖a * b‖ ^ 2 ≤ (C * ‖b‖) ^ 2 := by
    rw [h1, mul_pow, h2]
    exact h.2 b
  exact abs_le_of_sq_le_sq hsq (mul_nonneg h.1 (norm_nonneg b)) |>
    fun habs => le_trans (le_abs_self _) habs

/-- Boundedness hypothesis gives the operator bound on the pre-Hilbert space. -/
theorem norm_rep_le_of_isBounded {a : A} {C : ℝ}
    (h : S.IsBoundedLeftMul a C)
    (x : letI := gnsSeminormed S
         letI := gnsInnerProductSpace S
         SeparationQuotient A) :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    ‖rep S a x‖ ≤ C * ‖x‖ := by
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk x
  rw [rep_mk, SeparationQuotient.norm_mk, SeparationQuotient.norm_mk]
  exact norm_leftMul_le_of_isBounded S h b

/-- The bounded representation operator on the pre-Hilbert space. -/
def repCLM (a : A) (C : ℝ) (h : S.IsBoundedLeftMul a C) :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    SeparationQuotient A →L[𝕜] SeparationQuotient A :=
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  (rep S a).mkContinuous C (norm_rep_le_of_isBounded S h)

theorem norm_repCLM_le (a : A) (C : ℝ) (h : S.IsBoundedLeftMul a C) :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    ‖repCLM S a C h‖ ≤ C := by
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  exact LinearMap.mkContinuous_norm_le _ h.1 _

/-- Extension of a bounded left-multiplication operator to the Hilbert-space
completion, via `LinearMap.extendOfNorm` along the dense embedding. -/
def repCompletion (a : A) (C : ℝ) (h : S.IsBoundedLeftMul a C) :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    UniformSpace.Completion (SeparationQuotient A) →L[𝕜]
      UniformSpace.Completion (SeparationQuotient A) :=
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  LinearMap.extendOfNorm
    ((UniformSpace.Completion.toComplL.comp (repCLM S a C h)).toLinearMap)
    (UniformSpace.Completion.toComplₗᵢ.toLinearMap)

theorem repCompletion_coe_mk (a b : A) (C : ℝ) (h : S.IsBoundedLeftMul a C) :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    repCompletion S a C h ((SeparationQuotient.mk b :
        SeparationQuotient A) : UniformSpace.Completion (SeparationQuotient A))
      = ((SeparationQuotient.mk (a * b) :
        SeparationQuotient A) : UniformSpace.Completion (SeparationQuotient A)) := by
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  have hdense : DenseRange
      (UniformSpace.Completion.toComplₗᵢ.toLinearMap :
        SeparationQuotient A →ₗ[𝕜]
          UniformSpace.Completion (SeparationQuotient A)) :=
    UniformSpace.Completion.denseRange_coe
  have hnorm : ∃ C' : ℝ, ∀ x : SeparationQuotient A,
      ‖(UniformSpace.Completion.toComplL.comp (repCLM S a C h)) x‖
        ≤ C' * ‖(UniformSpace.Completion.toComplₗᵢ.toLinearMap :
            SeparationQuotient A →ₗ[𝕜]
              UniformSpace.Completion (SeparationQuotient A)) x‖ := by
    refine ⟨C, fun x => ?_⟩
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      UniformSpace.Completion.coe_toComplL, UniformSpace.Completion.norm_coe,
      LinearIsometry.coe_toLinearMap, UniformSpace.Completion.coe_toComplₗᵢ]
    exact norm_rep_le_of_isBounded S h x
  have := LinearMap.extendOfNorm_eq hdense hnorm (SeparationQuotient.mk b)
  simpa [repCompletion, repCLM, rep_mk] using this

theorem norm_repCompletion_apply_le (a : A) (C : ℝ) (h : S.IsBoundedLeftMul a C)
    (x : letI := gnsSeminormed S
         letI := gnsInnerProductSpace S
         UniformSpace.Completion (SeparationQuotient A)) :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    ‖repCompletion S a C h x‖ ≤ C * ‖x‖ := by
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  apply LinearMap.norm_extendOfNorm_apply_le
    UniformSpace.Completion.denseRange_coe
  intro y
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
    UniformSpace.Completion.coe_toComplL, UniformSpace.Completion.norm_coe,
    LinearIsometry.coe_toLinearMap, UniformSpace.Completion.coe_toComplₗᵢ,
    ContinuousLinearMap.coe_coe]
  exact norm_rep_le_of_isBounded S h y

/-- Cyclicity in the completion: the algebra orbit of the vacuum is dense,
since it is the whole pre-Hilbert space and that embeds densely. -/
theorem denseRange_vacuum_orbit :
    letI := gnsSeminormed S
    letI := gnsInnerProductSpace S
    DenseRange (fun a : A => ((SeparationQuotient.mk a :
        SeparationQuotient A) : UniformSpace.Completion (SeparationQuotient A))) := by
  letI := gnsSeminormed S
  letI := gnsInnerProductSpace S
  have h : (fun a : A => ((SeparationQuotient.mk a :
        SeparationQuotient A) : UniformSpace.Completion (SeparationQuotient A)))
      = ((↑) : SeparationQuotient A →
          UniformSpace.Completion (SeparationQuotient A)) ∘ SeparationQuotient.mk :=
    rfl
  rw [h]
  exact UniformSpace.Completion.denseRange_coe.comp
    SeparationQuotient.surjective_mk.denseRange
    (UniformSpace.Completion.continuous_coe _)


end OSReconstruction

end
