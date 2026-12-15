import Mathlib.Analysis.InnerProductSpace.Completion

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

What is NOT here (see README.md): Euclidean covariance, locality, cluster
decomposition, the Hamiltonian / time-translation semigroup, vacuum vector,
spectral condition, mass gap. This is only the GNS Hilbert-space step of OS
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

end OSReconstruction

end
