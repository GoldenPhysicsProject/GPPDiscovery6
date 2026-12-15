# CM K3 discriminant saturation test — design note

2026-12-15. Filed for Turbo audit; not banked. Design only; no computation run yet.

## Idea

Hodge for K3 surfaces is the one place Hodge acquires a BSD-style target
covolume: the period determines the transcendental lattice `T_X`, hence
(via `NS(X) = T_X^⊥` in the unimodular K3 lattice
`L = U^3 ⊕ E8(-1)^2`, signature (3,19)) the discriminant of the
Néron–Severi lattice: `|disc NS(X)| = |disc T_X|`.

So: produce divisor classes by any method, take a maximal independent set
of rank `ρ = rank NS(X)`, compute their Gram (intersection) determinant
`D_prod`. By the saturation/index lemma (`SaturationIndex.lean`),

  `D_prod = m² · disc NS(X)`,  `m = [NS(X) : produced sublattice]`.

- `m = 1`: produced divisors saturate NS — production complete, certified.
- `m > 1`: exactly `m` worth of missing divisor classes, quantified.
- Ratio not a perfect square: error in period/discriminant accounting or
  produced classes not all algebraic/independent — falsifier for the setup.

This turns "did we find all the cycles?" into an auditable number, the
same audit BSD's regulator formula provides for rational points.

## Concrete example choice

Singular K3 (ρ = 20, maximal Picard rank; CM by an imaginary quadratic
field). Simplest explicit family: Kummer surface of a product of CM
elliptic curves, e.g. `X = Kum(E_i × E_i)`, `E_i = ℂ/(ℤ + iℤ)`.

- `T_X` has rank 2; for `E_i × E_i` the transcendental lattice is known
  explicitly (form `⟨4⟩ ⊕ ⟨4⟩`-type up to the Kummer scaling — exact form
  to be pinned from Shioda–Inose / Nikulin tables before computing;
  do not trust memory for the discriminant value).
- Produced divisors are concrete: 16 exceptional curves over the 2-torsion
  points, plus pullbacks of `E_i × {pt}`, `{pt} × E_i`, and the diagonal /
  graphs of CM endomorphisms (multiplication by `i`) to reach rank 20.
- Intersection matrix is computable by hand / small script; determinant
  via exact integer arithmetic (Python `fractions`/sympy or PARI `qfminim`
  style), script + log filed together per bench numeric discipline.

Expected outcome: `m = 1` if the standard generators saturate (a check of
the pipeline on a known case), making this a calibration run. The
interesting runs are singular K3s where only some divisors are known
explicitly (e.g. from a quartic model with few visible lines/conics):
there `m > 1` predicts missing classes with exact index.

## Steps

1. Pin `disc T_X` for `Kum(E_i × E_i)` from a cited source (Shioda–Inose
   structure theorem; discriminant form of `T_X`).
2. List produced divisor classes, compute 20×20 intersection Gram matrix
   exactly; verify signature (1,19) as sanity check.
3. Compute `D_prod / |disc NS|`; check perfect square; report `m`.
4. If `m > 1` on the calibration example: find the missing saturation
   (divisibility in `L` — classes in `NS ⊗ ℚ` integral against all of `L`),
   which is itself the production step the test is designed to force.
5. Repeat on a quartic K3 with known ρ but few explicit divisors.

## Caveats

- Sign conventions: `disc NS` sign is `(-1)^{ρ-1}`-ish; use absolute values
  for the ratio, track sign separately.
- ρ must be known independently (period/CM data), else rank deficiency
  masquerades as saturation failure — the test audits saturation at fixed
  rank, not the rank itself. That is exactly the Hodge production gap,
  measured rather than closed.
- Nothing here proves Hodge; it is a diagnostic/audit instrument, same
  status as the BSD saturation ratio.
