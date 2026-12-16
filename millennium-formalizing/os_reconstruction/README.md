# OS reconstruction skeleton (2026-12-15)

Filed for Turbo audit (batches 1-2 on 2026-12-15; step 3 and two-pole ghost falsifier in batch 3; step 4 dense domain and n-pole ghost test in batch 4, step 5 resolvent/closedness in batch 6, 2026-12-16); not banked.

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
- **Vacuum / cyclicity**: done in step 2 below, with `ω 1 = 1` as explicit
  hypothesis. No cluster decomposition, so no uniqueness of vacuum.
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

1. ~~Vacuum + representation~~ — done, step 2 below.
2. Abstract contraction semigroup from a one-parameter group of
   form-preserving algebra automorphisms commuting with `θ`; self-adjoint
   generator statement.
3. Transfer-matrix gap ratio lemma (finite-dimensional first):
   `‖T|_{Ω⊥}‖ ≤ e^{-m}` iff spectral gap — separates positivity from gap.

## Step 2 (2026-12-15): vacuum + representation boundedness

Added to the same file, compiles on v4.35, no sorry, headline results
(`θ_one`, `vacuum_cyclic`, `inner_rep_adjoint`,
`norm_repCompletion_apply_le`, `repCompletion_coe_mk`) standard-three only.

Proved:

- `θ_one : θ 1 = 1` — derived from involution + anti-multiplicativity, not
  assumed. `form_one_left : form 1 a = ω a`, `form_one_right`.
- `null_left_ideal`: null space is a left ideal
  (`form (a*b) (a*b) = form b (θ a * a * b) = 0` by the radical
  characterization), so left multiplication descends to the pre-Hilbert
  quotient with **no boundedness hypothesis**: `rep a`, with `rep_mk`,
  `rep_one`, `rep_mul`, `rep_add`.
- `inner_rep_adjoint : ⟪rep a x, y⟫ = ⟪x, rep (θ a) y⟫` — algebraic
  `*-representation`, `θ a` is the adjoint.
- Vacuum `Ω = [1]`: `norm_vacuum` (`‖Ω‖ = 1` under explicit hypothesis
  `ω 1 = 1`), `inner_vacuum_mk : ⟪Ω, [a]⟫ = ω a`, `rep_vacuum`,
  `vacuum_cyclic` (orbit of `Ω` is the whole pre-Hilbert space),
  `denseRange_vacuum_orbit` (dense in the completion).
- Boundedness is **not** automatic and is stated as the explicit hypothesis
  `IsBoundedLeftMul S a C := 0 ≤ C ∧ ∀ b, re (form (a*b) (a*b)) ≤ C² · re (form b b)`.
  Under it: seminorm bound on `A`, operator bound on the quotient,
  `repCLM` with `‖repCLM‖ ≤ C`, and `repCompletion` — extension to a bounded
  operator on the Hilbert-space completion via `LinearMap.extendOfNorm`,
  with `repCompletion_coe_mk` (agreement on the dense subspace) and
  `norm_repCompletion_apply_le` (`‖repCompletion x‖ ≤ C‖x‖`).

Gaps / honesty:

- No formalized counterexample showing boundedness can fail; the obstruction
  is the standard unbounded-`*-algebra` phenomenon (CCR-type), cited, not
  proved here. The hypothesis is exactly the missing input.
- `repCompletion` is per-element under its own bound `C`; no bundled
  `*-algebra → B(H)` map, no proof that bounds compose/multiply, no
  `C*`-identity. Those are bookkeeping, not obstructions.
- Still no semigroup/Hamiltonian, cluster, or gap (see gaps above).

## Step 3 (filed 2026-12-16, batch 3)

`SemigroupGenerator.lean` (255 lines): contraction semigroup → generator.
Mathlib v4.35 survey: finite-dimensional spectral theorem and Banach-algebra
`exp` exist; no Stone theorem, no Hille–Yosida, no C₀-semigroup generator
theory. Formalized by hand: `SymmetricContractionSemigroup` (T 0 = 1,
semigroup law, symmetric contractions, strong continuity at 0), generator
domain via difference quotient, strong continuity at all times, generator
symmetric and dissipative on its domain (so H = −G positive there),
T s preserves domain and commutes with G. Compiles targeted v4.35,
standard-three axioms, no sorry. Gaps at step 3 (domain density and
closedness closed in steps 4-5 below): self-adjointness
(Stone/Hille–Yosida), infinite-dimensional spectral theorem,
mass gap — none claimed.

## Step 4 (filed 2026-12-16, batch 4)

Domain density, appended to `SemigroupGenerator.lean` (now 462 lines).
Averaging approximants `avg h x = h⁻¹ • ∫ s in 0..h, T s x` (orbit
extended to real time via `Real.toNNReal`): `tendsto_avg`
(`avg h x → x` as `h ↓ 0`), `memDomain_avg` (for `h > 0`, `avg h x`
is in the generator domain and `G (avg h x) = h⁻¹ • (T h x - x)`),
`tendsto_generator_avg` (graph-norm convergence on the domain), and
headline `dense_domain : Dense {x | MemDomain x}`. Needs
`[CompleteSpace E]` (Bochner integral + `T t` commuting with it via
`ContinuousLinearMap.integral_comp_comm`); in OS reconstruction `E`
is the GNS Hilbert space, complete by construction. Compiles targeted
on Lean v4.35 (`lake env lean` in `~/workspace/gppverify-toolchain`),
exit 0, no warnings, no sorry/admit/`native_decide`/bare
`import Mathlib`; all nine headline theorems standard-three only
(`#print axioms` in-file).

Gaps remaining after step 4 (closedness closed in step 5):
self-adjointness of `G` (Stone / Hille–Yosida, absent from
Mathlib), derivation of `T` itself from
time translations on the GNS space (positive-time subalgebra +
reflection identification — the semigroup is still assumed, not
constructed), cluster decomposition, mass gap.

## Ghost-pole tests (batches 3-4)

`GhostPoleFalsifier.lean` (batch 3, two poles) and
`GhostPoleNPole.lean` (batch 4, n poles, 198 lines): reflected form
splits as a sum of squares per pole; isolating weights expose any
negative residue; reflection positivity iff all residues nonnegative
(finite exponential kernel, distinct rates). No general spectral
measure or continuum OS claim.

## Step 5 (filed 2026-12-16, batch 6)

Resolvent surjectivity + closedness, appended to
`SemigroupGenerator.lean` (now 757 lines). For `λ > 0`, the Laplace
transform `resolvent λ y = ∫ t in Ioi 0, exp (-λ*t) • T t y`
(integrable by exponential decay against the contraction bound) lies
in the generator domain and solves `(λ - G) x = y`
(`memDomain_resolvent`, `resolvent_surjective` — the Hille–Yosida
range condition). Proof: shift identity
`T h (resolvent λ y) = exp (λh) • (resolvent λ y - ∫₀ʰ exp (-λt) T t y)`
via finite-interval limits, then difference quotient
`→ λx - y` using `(exp (λh)-1)/h → λ` and the step-4 averaging limit.
Dissipativity bound `λ‖x‖ ≤ ‖(λ-G)x‖` on the domain
(`norm_le_resolvent_apply`), and sequential closedness of the graph
(`generator_closed_seq`: `uₙ` in domain, `uₙ → x`, `G uₙ → z` implies
`x` in domain and `G x = z`, via resolvent at `λ = 1` + the bound).
Needs `[CompleteSpace E]` as in step 4. Compiles targeted on Lean
v4.35 (`lake env lean` in `~/workspace/gppverify-toolchain`), exit 0,
no sorry/admit/`native_decide`/bare `import Mathlib`; all four new
headline theorems standard-three only (`#print axioms` in-file).

Gaps remaining: self-adjointness of `G`/`H` (Stone / infinite-dim
spectral theorem, absent from Mathlib — dense domain + closed +
symmetric + range condition is most of the way, but the final
identification is not formalized), derivation of `T` from GNS time
translations, cluster decomposition, mass gap.
