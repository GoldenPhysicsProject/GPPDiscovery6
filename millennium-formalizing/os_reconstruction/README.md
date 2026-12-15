# OS reconstruction skeleton (2026-12-15)

Filed 2026-12-15 for Turbo audit; not banked. One file: `OSReconstruction.lean` (223 lines).

## Compile

Port-checked targeted against Lean v4.35.0 (see `../PORT-CHECK-v4.35.md`):
`lake env lean os_reconstruction/OSReconstruction.lean` in the v4.35
toolchain checkout. Result: compiles, **no sorry anywhere**; warnings only
(`letI`-vs-`let` style lints, one class-def-reducibility warning).
`#print axioms` on the four headline results: standard three only
(`propext`, `Classical.choice`, `Quot.sound`).

## Mathlib survey (what already exists)

- `PreInnerProductSpace.Core 𝕜 F` (`Mathlib/Analysis/InnerProductSpace/Defs.lean`):
  exactly a positive-semidefinite sesquilinear form (Hermitian, `re ⟪x,x⟫ ≥ 0`,
  additive/conjugate-linear in first argument). Cauchy–Schwarz is proved for it
  (`InnerProductSpace.Core.inner_mul_inner_self_le`).
- `InnerProductSpace.Core.toSeminormedAddCommGroup` + `InnerProductSpace.ofCore`:
  a Core gives a seminormed inner product space (seminorm, not norm — null
  vectors have norm 0).
- `SeparationQuotient E` (`Mathlib/Analysis/InnerProductSpace/Completion.lean`):
  quotient by inseparability; Mathlib already gives it `NormedAddCommGroup`,
  `NormedSpace`, and `InnerProductSpace` instances.
- `UniformSpace.Completion E`: `CompleteSpace` + `InnerProductSpace` instances
  already in Mathlib; `HilbertSpace 𝕜 E` is just the bundled structure
  (normed + inner product + complete).

So the entire GNS Hilbert-space step is: build the Core, then let Mathlib run.
No quotient-by-null-space construction had to be written by hand; instead we
proved the separation quotient *is* the quotient by the null space.

## What is proved here

1. `ReflectionPositiveState 𝕜 A`: algebra `A` over `RCLike 𝕜`, reflection `θ`
   (conjugate-linear, anti-multiplicative, involutive), linear functional `ω`
   with `ω (θ a) = conj (ω a)`, reflection positivity `0 ≤ re (ω (θ a * a))`.
2. `form a b = ω (θ a * b)` is sesquilinear and Hermitian
   (`conj (form b a) = form a b`, using `ω_θ` + anti-multiplicativity).
3. `toPreInnerCore : PreInnerProductSpace.Core 𝕜 A` — the GNS form is PSD.
4. Cauchy–Schwarz for `form` (inherited from Mathlib Core API).
5. `nullSubmodule`: `{a | form a a = 0}` is a submodule, and equals the radical
   `{a | ∀ b, form a b = 0}` (`mem_nullSubmodule_iff_forall`).
6. `preHilbert_innerProductSpace`: separation quotient of `A` (GNS seminorm)
   is a normed inner product space.
7. `hilbertSpace_completion`: its completion is a `HilbertSpace 𝕜 _`.
8. `separationQuotient_mk_eq_mk_iff`: `mk a = mk b ↔ a - b ∈ nullSubmodule` —
   the quotient in (6) is exactly quotient-by-null-space, not an abstraction.

Instances are installed only via local `letI` (never global), so no diamond
with any pre-existing structure on `A`. Caveat: because of that, downstream
users must carry the `letI`s explicitly; there is no bundled
`PreHilbert S` type synonym with instances attached (an `abbrev` hiding the
`letI`s breaks instance search — tried, removed).

## Gaps vs full Osterwalder–Schrader

This is only the abstract GNS step. Missing, in rough order of difficulty:

- **No Schwinger functions / Euclidean field**: `A` is an abstract algebra;
  OS starts from correlation functions on test functions over ℝ⁴ with
  temperedness (OS0), Euclidean covariance (OS1), symmetry (OS2), locality (OS3).
  None of that is stated, let alone proved.
- **No positive-time subalgebra**: real OS reflection positivity is positivity
  only on observables supported in `x⁰ > 0`, with `θ` flipping time. Here `θ`
  acts on the whole algebra and positivity is for all `a ∈ A` — the abstract
  *-algebra GNS form, stronger/simpler than the OS hypothesis.
- **No vacuum vector / cyclicity**: `θ 1 = 1` and normalization `ω 1 = 1` are
  not assumed, so no distinguished vacuum `Ω = [1]`, no cyclicity statement.
- **No time translations / Hamiltonian**: the contraction semigroup
  `T(t) = e^{-tH}`, `H ≥ 0` self-adjoint, is the actual reconstruction output;
  nothing here. This needs a strongly continuous semigroup on the completion
  plus Hille–Yosida / spectral theorem — check Mathlib coverage separately.
- **No cluster decomposition (OS4)**, hence no uniqueness of vacuum.
- **No mass gap**: even with `H`, `spec H ⊆ {0} ∪ [Δ, ∞)` is the Clay-hard
  part; reflection positivity alone gives only `H ≥ 0`.
- **No construction of the theory**: for Yang–Mills, producing a nontrivial
  continuum Euclidean measure satisfying OS axioms is the open problem;
  this skeleton assumes the state is handed to us.

## Next formalizable steps (in order)

1. Add `θ_one`, `ω_one` hypotheses; vacuum vector in the completion, cyclicity
   of the algebra action (needs a representation: left multiplication descends
   to the quotient — boundedness is NOT automatic, that's a real lemma:
   `form (a*b) (a*b) ≤ C form b b` fails in general without extra hypotheses).
2. Abstract contraction semigroup from a one-parameter group of
   form-preserving algebra automorphisms commuting with `θ`; self-adjoint
   generator statement.
3. Transfer-matrix gap ratio lemma (finite-dimensional first):
   `‖T|_{Ω⊥}‖ ≤ e^{-m}` iff spectral gap — separates positivity from gap.
