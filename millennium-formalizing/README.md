# Millennium formalizing batches (2026-12-15)

Filed for Turbo audit (batches 1-2 on 2026-12-15, batches 3-4 and 6 on
2026-12-16, batches 7-9 on 2026-12-17, batch 10 on 2026-12-18, batch 11 on 2026-12-19, batches 12-14 on 2026-12-20, batches 15-16 on 2026-12-21, batches 17-19 on 2026-12-22, batches 20-21 on 2026-12-23, batches 22-23 on 2026-12-24); batches 1-6 audited PASS per piece at filed scope
(Turbo, 2026-12-16); **nothing banked**.
This is reading-vs-production infrastructure / obstruction bookkeeping,
**not prize progress**: small proved pieces and one numerical diagnostic
that separate what a Gram/positivity reading can certify from what still
has to be produced.

## Batch 1 contents

- `GramBlindness.lean` — even and odd binomial weights for `m = 2N + 1`
  are nonnegative, disjointly supported, distinct, and have identical
  Gram matrices in degrees `j, k ≤ N`. A finite Gram reading need not
  identify the underlying weights.
- `SaturationIndex.lean` — changing basis by an integer matrix `P`
  multiplies a Gram determinant by `(det P)^2`. Equal determinant
  certifies index `±1`; index at least 2 forces at least `4×` the
  target determinant (positive-target case). Reading can audit
  saturation; it does not manufacture the missing witnesses.
- `K3-saturation-test-design.md` — original design note (batch 1);
  superseded by the two filed calibrations in batches 3-4 and 6.
- `os_reconstruction/` — abstract Osterwalder–Schrader GNS skeleton
  (batch 1) plus step 2 (batch 2, below).
- `kappa_N/` — numerical diagnostic only; batch 1 float64
  (`kappa_N.py` + `kappa_N.log`), batch 2 mpmath extension below.
- `PORT-CHECK-v4.35.md` — batch 1 targeted compile record, Lean v4.35.0.

## Batch 2 contents (2026-12-15, second audit round)

- `os_reconstruction/OSReconstruction.lean` step 2 (557 lines total) —
  vacuum `Ω = [1]` (unit under explicit hypothesis `ω 1 = 1`),
  cyclicity, algebraic `*-representation` by left multiplication on the
  GNS quotient with no boundedness hypothesis, and bounded extension to
  the Hilbert-space completion under the explicit hypothesis
  `IsBoundedLeftMul`. Still no Schwinger functions,
  semigroup/Hamiltonian, cluster decomposition, or mass gap; see its
  README for the gap list.
- `TransferMatrixGap.lean` — quadratic-form gap-ratio equivalence:
  for symmetric positive `T ≤ 1` with unit vacuum `T v = v`, the form
  bound on `vᗮ`, the norm bound `‖T x‖ ≤ e^{-m}‖x‖` on `vᗮ`, and
  exponential decay of iterates are equivalent. Positivity upgrades a
  form bound to a norm bound with the same constant. Separates
  positivity from a gap; constructs neither a transfer matrix nor a
  gap for any actual theory.
- `navier_stokes/` — scaling-criticality obstruction skeleton:
  `‖u_λ‖_{L^p} = λ^{1-3/p}‖u‖_{L^p}` under Navier–Stokes rescaling
  (energy `p = 2` supercritical, `p = 3` critical, unique critical
  exponent), `Ḣ^{1/2}` exponent arithmetic, and the enstrophy ODE
  equality case blowing up in finite time. No PDE, no Sobolev
  embedding, no regularity claim; see its README.
- `kappa_N/kappa_mp.py` + `kappa_mp.log` + `kappa_mp_n64.log` —
  mpmath (dps=70) extension of the κ diagnostic to `L = 0.8, 0.9, 1.0`:
  fixed-window plateau keeps collapsing super-exponentially
  (κ₆₄ ≈ 5.9e-12, 5.1e-17, 1.7e-23), no negative κ; near-null mode
  hides below the first zero γ₁. Numerical evidence only; no claim
  about RH. Details and falsifiers in `kappa_N/README.md`.

## Batch 3 contents (2026-12-16, third audit round)

- `os_reconstruction/SemigroupGenerator.lean` step 3, `GhostPoleFalsifier.lean`
  (two-pole), `pnp/ShannonCounting.lean`, `k3_saturation/` step 1
  (index 32), `bsd_saturation/` (389a1 numerical audit),
  `ConstantWeightObstruction.lean`. See Week 29 batch-3 entry for scope.

## Batch 4 contents (2026-12-16, fourth audit round)

- `SaturationIndexConverse.lean` — saturation criterion both ways:
  Gram determinant equals index squared times target determinant;
  index 1 iff determinants match (converse needs `G.det != 0`).
- `k3_saturation/k3_saturation_step2.py` + log + updated README —
  five glue classes halve the index 32 -> 16 -> 8 -> 4 -> 2 -> 1;
  produced lattice equals `NS(X)` on the calibration example.
  Exact arithmetic; `rho`/`disc` remain inputs, not Hodge progress.
- `os_reconstruction/GhostPoleNPole.lean` — n-pole ghost test:
  reflection positivity iff all residues nonnegative (finite kernel).
- `os_reconstruction/SemigroupGenerator.lean` step 4 — generator
  domain dense via averaging approximants under `[CompleteSpace E]`.
  Still no closedness/self-adjointness or mass gap.
- `bsd_saturation_sha/` — numerical audit with nontrivial Sha:
  ratio measures `m^2/|Sha|`, never `m` alone (571.b1 and
  154560.ga1, analytic Sha 4). Numerical/LMFDB inputs, not BSD progress.
- `PLAIN-SUMMARY.md` — plain-language summary of the whole factory.
- Updated `os_reconstruction/README.md` and `k3_saturation/README.md`.

Batch 4 Lean files compile targeted on Lean v4.35.0, standard-three
axioms on headlines, no sorry/admit/native_decide/bare
`import Mathlib`. Both scripts rerun byte-identical to filed logs.
Tools sharper; not prize progress.

## Batch 6 contents (2026-12-16, next audit round; batch 5 numbering
was the local label for the converse filed in batch 4)

- `os_reconstruction/SemigroupGenerator.lean` step 5 — resolvent
  surjectivity (`lambda - G` surjective for `lambda > 0`, Laplace
  transform in domain), dissipativity bound, sequential closedness
  of the generator graph. Self-adjointness still not formalized.
- `weil_positivity/` — finite Weil-positivity toy: Hankel Gram PSD
  iff every residue nonnegative, positive definite iff every residue
  positive, determinant audit. Finite poles only; not RH.
- `k3_saturation_sqrt2/` — second K3 calibration, CM by Z[sqrt(-2)]:
  disc -32, produced index 32, partial glue to index 8, deliberately
  incomplete. Exact arithmetic; inputs labelled.
- Updated `os_reconstruction/README.md` (step 5).

Batch 6 Lean files compile targeted on Lean v4.35.0, standard-three
axioms, no sorry/admit/native_decide/bare `import Mathlib`; K3 script
rerun byte-identical. Tools sharper; not prize progress.

## Batch 7 contents (2026-12-17)

- `hessian_blindness/HessianBlindness.lean` — two 1D potentials with
  identical Taylor jet at 0 through cubic order (difference
  `x^4 (x^2 - 9/4)`), ground energies 0 vs at most -1/2 (bounded
  below by -2). Elementary shadow of Krieg's same-Hessian phenomenon;
  agreement at a point only, not the SO(10) plane result. Calibration
  toy for Gram blindness: readings audit, they do not identify.

Batch 7 Lean file compiles targeted on Lean v4.35.0, standard-three
axioms, no sorry/admit/native_decide/bare `import Mathlib`.
Tools sharper; not prize progress.

## Batch 8 contents (2026-12-17)

- `ym_uniformity/GapUniformityFalsifier.lean` — Yang-Mills uniformity
  falsifiers: pointwise gap `Delta(a)=a^2 > 0` with ratio -> 0 (no
  uniform continuum gap from fixed-regulator gaps alone); uniform
  ratio bound `c*a <= Delta(a)` preserves positivity (the shape
  obligation U2 must take); celestial map into fewer observables
  than modes is never injective. Elementary toys; no YM gap claimed.

Batch 8 Lean file compiles targeted on Lean v4.35.0, standard-three
axioms, no sorry/admit/native_decide/bare `import Mathlib`.
Tools sharper; not prize progress.

## Batch 9 contents (2026-12-17)

- `ym_light_clock/LightClockGap.lean` + `LIGHT-CLOCK-NOTE.md` —
  confined light-clock toy (Turbo Spark's gluon picture): antiphase
  standing wave, confined gap exactly `pi*c/L`, free waves no gap,
  gap -> 0 unconfined. Toy only; not Yang-Mills.

Batch 9 Lean file compiles targeted on Lean v4.35.0, standard-three
axioms, no sorry/admit/native_decide/bare `import Mathlib`.
Tools sharper; not prize progress.

## Batch 10 contents (2026-12-18)

- `bounded_confinement/BoundedConfinementGap.lean` + `BATCH10-NOTE.md`
  — bounded confinement iff uniform gap (joins batches 8 and 9):
  lengths bounded above give uniform gap `pi*c/Lmax`; a uniform gap
  forces lengths bounded; arbitrarily large boxes, arbitrarily small
  gaps. Toy only; not Yang-Mills.

Batch 10 Lean file compiles targeted on Lean v4.35.0, standard-three
axioms, no sorry/admit/native_decide/bare `import Mathlib`.
Tools sharper; not prize progress.

## Batch 11 contents (2026-12-19)

- `offdiagonal_positivity/OffDiagonalPositivity.lean` +
  `BATCH11-NOTE.md` — 2x2 shadow of Vishwakarma's forbidden-diagonal
  positivity preservers: off-diagonal-only preservation iff pointwise
  contraction `(f b)^2 <= b^2`; `f b = -b` passes every 2x2
  off-diagonal test, fails on the diagonal. Toy only; no
  classification, Weil form, or RH claimed.

Batch 11 Lean file compiles targeted on Lean v4.35.0, standard-three
axioms, no sorry/admit/native_decide/bare `import Mathlib`.
Tools sharper; not prize progress.

## Batch 12 contents (2026-12-20)

- `relative_phase/RelativePhaseBlindness.lean` + `BATCH12-NOTE.md` —
  two-channel toy: local squared norms are 1 at every relative
  phase, sewn energy `2 + 2 cos theta` ranges 0 to 4, so no function
  of local readings computes the sewn energy. Shadow of the bench's
  no-relative-phase-fixing label; no e_corr or RH claimed.

Batch 12 Lean file compiles targeted on Lean v4.35.0, standard-three
axioms, no sorry/admit/native_decide/bare `import Mathlib`.
Tools sharper; not prize progress.

## Batch 13 contents (2026-12-20)

- `quadrature_phase/QuadratureFixesPhase.lean` + `BATCH13-NOTE.md` —
  positive half of batch 12: one joint sewn-energy reading recovers
  the in-phase component `c = (E-2)/2` exactly but is mirror-blind
  in `s`; the oriented quadrature reading plus energy determines
  `(c, s)` completely; endpoints E=0 and E=4 are unique. Toy only;
  no e_corr or RH claimed.

Batch 13 Lean file compiles targeted on Lean v4.35.0, standard-three
axioms, no sorry/admit/native_decide/bare `import Mathlib`.
Tools sharper; not prize progress.

## Batch 14 contents (2026-12-20)

- `three_channel/ThreeChannelSewing.lean` + `BATCH14-NOTE.md` —
  three unit channels: configurations A and B share the same total
  sum and total energy but pairwise inner products differ
  (1,-1,-1 vs 0,0,-1), so no function of locals + total computes
  pairwise sewing; pairwise joint energies recover each inner
  product exactly. Toy only; no e_corr or RH claimed.

Batch 14 Lean file compiles targeted on Lean v4.35.0, standard-three
axioms, no sorry/admit/native_decide/bare `import Mathlib`.
Tools sharper; not prize progress.

## Batch 15 contents (2026-12-21)

- `orientation/GramCannotOrient.lean` + `BATCH15-NOTE.md` — even all
  pairwise inner products (full Gram data) cannot fix orientation:
  mirror configurations share Gram entries 3/5, 3/5, -7/25 with
  det -24/25 vs +24/25; Lagrange identity fixes |det| from Gram
  data, sign is the one missing oriented datum. Toy only; no
  e_corr or RH claimed.

Batch 15 Lean file compiles targeted on Lean v4.35.0, standard-three
axioms, no sorry/admit/native_decide/bare `import Mathlib`.
Tools sharper; not prize progress.

## Batch 16 contents (2026-12-21)

- `one_global_sign/OneGlobalSign.lean` + `BATCH16-NOTE.md` —
  orientation signs are locked: product of two oriented areas is a
  Gram expression, so no sign flips alone; missing datum beyond
  Gram data is exactly one global mirror bit, not one per pair
  (sharpening batch 15); one nonzero oriented reading plus Gram
  data determines all others. Toy only; no e_corr or RH claimed.

Batch 16 Lean file compiles targeted on Lean v4.35.0, standard-three
axioms, no sorry/admit/native_decide/bare `import Mathlib`.
Tools sharper; not prize progress.

## Batch 17 contents (2026-12-22)

- `coherence_two/CoherenceExactlyTwo.lean` + `BATCH17-NOTE.md` —
  coherence is checkable and leaves exactly two choices: a rival
  assignment passing all three pairwise product checks is the
  original or its global mirror; tree-shaped checks leave a scaling
  freedom, the cycle-closing check fixes magnitudes. Toy only; no
  e_corr or RH claimed.

Batch 17 Lean file compiles targeted on Lean v4.35.0, standard-three
axioms, no sorry/admit/native_decide/bare `import Mathlib`.
Tools sharper; not prize progress.

## Batch 18 contents (2026-12-22)

- `odd_cycle/OddCycleKillsGhost.lean` + `BATCH18-NOTE.md` — a cycle
  is not enough, it must be odd: square product checks leave an
  alternating scaling ghost; one diagonal check kills it, leaving
  exactly original or global mirror. Toy only; no e_corr or RH
  claimed.

Batch 18 Lean file compiles targeted on Lean v4.35.0, standard-three
axioms, no sorry/admit/native_decide/bare `import Mathlib`.
Tools sharper; not prize progress.

## Batch 19 contents (2026-12-22)

- `one_norm/OneNormKillsGhost.lean` + `BATCH19-NOTE.md` — square
  product-check rivals classified exactly as the alternating
  rescaling family (mirror is t = -1 inside a continuum); one norm
  reading at one corner collapses it to exactly original or mirror,
  same on a tree. Toy only; no e_corr or RH claimed.

Batch 19 Lean file compiles targeted on Lean v4.35.0, standard-three
axioms, no sorry/admit/native_decide/bare `import Mathlib`.
Tools sharper; not prize progress.

## Batch 20 contents (2026-12-23)

- `gram_general/GramCannotOrientGeneral.lean` + `BATCH20-NOTE.md` —
  first general promotion: square Gram matrix determines a basis
  configuration up to exactly an orthogonal transformation;
  det(gram) = det^2; reflection in every dimension has identity Gram
  and determinant -1. Rectangular/Witt form not claimed. No e_corr
  or RH claimed.

Batch 20 Lean file compiles targeted on Lean v4.35.0, standard-three
axioms, no sorry/admit/native_decide/bare `import Mathlib`.
Tools sharper; not prize progress.

## Batch 21 contents (2026-12-23)

- `index_squared/IndexSquaredLaw.lean` + `BATCH21-NOTE.md` —
  index-squared law, square case: det(gram (A*M)) = det(gram A) *
  (det M)^2, integer form, unimodular invariance, doubling ghost,
  recovery by division when det M known nonzero. No BSD/Sha/OpenAI
  claim; rectangular form not claimed.

Batch 21 Lean file compiles targeted on Lean v4.35.0, standard-three
axioms, no sorry/admit/native_decide/bare `import Mathlib`.
Tools sharper; not prize progress.

## Batch 22 contents (2026-12-24)

- `rectangular_gram/RectangularGramRank.lean` + `BATCH22-NOTE.md` —
  rectangular real Gram matrix has same kernel and rank as the
  family; Gram det zero iff column dependence; falsifiers over
  complex plain transpose and indefinite diag(1,-1) locate
  positivity as load-bearing. No BSD/RH claim.

Batch 22 Lean file compiles targeted on Lean v4.35.0, standard-three
axioms, no sorry/admit/native_decide/bare `import Mathlib`.
Tools sharper; not prize progress.

## Batch 23 contents (2026-12-24)

- `complex_gram/ComplexGramRank.lean` + `BATCH23-NOTE.md` —
  conjugate-transpose complex Gram is PSD, same kernel/rank as
  family, (1,i) reads as 2; global unit phase invisible, relative
  phase visible. No BSD/RH claim.

Batch 23 Lean file compiles targeted on Lean v4.35.0, standard-three
axioms, no sorry/admit/native_decide/bare `import Mathlib`.
Tools sharper; not prize progress.

## Status labels

- Lean: all batch 1-6 Lean files compile targeted on Lean v4.35.0,
  standard-three axioms (`propext`, `Classical.choice`, `Quot.sound`),
  no `sorry`, no `native_decide`, no bare `import Mathlib`. Targeted
  compile only, not a GPPVerify root build.
- `kappa_N`: numerical evidence only. Batch 1 float64:
  `python3 kappa_N/kappa_N.py`. Batch 2 mpmath:
  `python3 kappa_N/kappa_mp.py` and
  `KAPPA_NMAX=64 python3 kappa_N/kappa_mp.py 0.8 0.9 1.0`;
  compare against the filed logs.
- K3: two calibrations filed (batches 3-4 disc -16 index 32 -> 1;
  batch 6 disc -32 index 32 -> 8); rho/disc are labelled inputs.
