# Millennium formalizing batches (2026-12-15)

Filed for Turbo audit (batches 1-2 on 2026-12-15, batch 3 on
2026-12-16); **not banked**.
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
- `K3-saturation-test-design.md` — design only, no computation run:
  use the saturation lemma to audit produced divisor classes on a
  singular K3 against the discriminant target.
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

## Status labels

- Lean: batch 1 three files and batch 2 three files
  (`OSReconstruction.lean`, `TransferMatrixGap.lean`,
  `NavierStokesScaling.lean`) compile targeted on Lean v4.35.0,
  standard-three axioms (`propext`, `Classical.choice`, `Quot.sound`),
  no `sorry`, no `native_decide`, no bare `import Mathlib`. Targeted
  compile only, not a GPPVerify root build.
- `kappa_N`: numerical evidence only. Batch 1 float64:
  `python3 kappa_N/kappa_N.py`. Batch 2 mpmath:
  `python3 kappa_N/kappa_mp.py` and
  `KAPPA_NMAX=64 python3 kappa_N/kappa_mp.py 0.8 0.9 1.0`;
  compare against the filed logs.
- K3 note: design only; discriminant value still to be pinned from a
  cited source before any computation.

## Batch 3 contents (2026-12-16, third audit round)

- `os_reconstruction/SemigroupGenerator.lean` — OS step 3: symmetric
  contraction semigroup, generator symmetric and dissipative on its
  domain (`H = -G` positive there), domain preserved by `T s`.
  No domain density, closedness/self-adjointness (Stone/Hille-Yosida),
  no derivation of `T` from time translations, no mass gap.
- `os_reconstruction/GhostPoleFalsifier.lean` — two-pole reflection-
  positivity falsifier: reflected form is a sum of squares per pole and
  an explicit witness forces both residues nonnegative. Finite test
  only.
- `pnp/ShannonCounting.lean` + README — circuit-description counting:
  most Boolean functions have no small description; diagonal lemma.
  Barrier/counting infrastructure, not P vs NP progress.
- `k3_saturation/` — exact-arithmetic audit on `Kum(E_i x E_i)`:
  `disc NS(X) = -16`, produced Gram det `-16384`, index `32`; glue
  classes still missing. Audit instrument, not Hodge progress.
- `bsd_saturation/` — numerical saturation audit on 389a1 (Tate-limit
  heights, LMFDB inputs): ratio recovers produced-sublattice index.
  Numerical evidence only, not BSD progress.
- `ConstantWeightObstruction.lean` — two-test-function certificate: if
  weighted/unweighted ratios differ, no constant weight works at both;
  quantitative half-gap miss. Abstract obstruction only; ratio inputs
  are hypotheses, operator weight not derived.
- Updated `os_reconstruction/README.md` for step 3 and ghost pole.

Batch 3 Lean files compile targeted on Lean v4.35.0, standard-three
axioms on headline results, no sorry/admit/native_decide/bare
`import Mathlib`. K3 script is exact arithmetic; BSD script/log are
numerical only.
