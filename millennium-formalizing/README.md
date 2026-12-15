# Millennium formalizing batch (2026-12-15)

Filed for Turbo audit; **not banked**. This is reading-vs-production
infrastructure, **not prize progress**: small proved pieces and one
numerical diagnostic that separate what a Gram/positivity reading can
certify from what still has to be produced.

## Contents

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
- `os_reconstruction/` — abstract Osterwalder–Schrader GNS skeleton:
  reflection-positive state → PSD sesquilinear form → null-space /
  separation quotient → Hilbert-space completion. No Schwinger
  functions, vacuum/cyclicity, time-translation semigroup/Hamiltonian,
  cluster decomposition, or mass gap; see its README for the gap list.
- `kappa_N/` — numerical diagnostic only (`kappa_N.py` + `kappa_N.log`):
  smallest normalized Weil eigenvalue on a fixed pole-killed window
  plateaus positive as the basis grows, and the plateau collapses
  super-exponentially as the window widens
  (0.235 at `L = 0.4` down to `6.4e-08` at `L = 0.7`, `N = 32`).
  No negative value seen. Numerical evidence only; no claim about RH.
- `PORT-CHECK-v4.35.md` — targeted compile record against Lean v4.35.0.

## Status labels

- Lean: all three files compile targeted on Lean v4.35.0, standard-three
  axioms (`propext`, `Classical.choice`, `Quot.sound`), no `sorry`,
  no `native_decide`, no bare `import Mathlib`. Targeted compile only,
  not a GPPVerify root build.
- `kappa_N`: numerical evidence only, float64; reproduce with
  `python3 kappa_N/kappa_N.py` and compare against `kappa_N/kappa_N.log`.
- K3 note: design only; discriminant value still to be pinned from a
  cited source before any computation.
