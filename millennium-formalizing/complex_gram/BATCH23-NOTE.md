# Batch 23, in plain language: conjugation rescues the reading, global phase is the blind spot

*Prepared 2026-12-24 evening, Christmas Eve. Proved,
compile-checked on Lean v4.35 (exit 0, no warnings), nine
headlines standard-three axioms only, not yet audited, nothing
banked. Batches 1–22 are audit-clean at filed scope, nothing
banked. Turbo's batch-22 audit suggested this conjugate-transpose
form; Daniel's adjustment today: build it straight in Lean and let
Lean decide.*

Batch 22 found the wall: over the complex numbers, plain transpose
forgets whole directions — the nonzero column `(1, i)` read as
Gram zero. The conjecture tonight: *put the conjugation back and
the memory returns; the only new blindness is phase.* Lean says
yes on both halves:

- **Memory rescued.** With conjugate transpose, the complex Gram
  matrix kills exactly what the family kills and remembers its
  rank exactly, any shape. That same column `(1, i)` now reads
  as `2`, not `0`. Positivity is back holding the wall.
- **Global phase invisible.** Rotate the whole family by one unit
  phase and the Gram reading does not move at all. Over the reals
  the blindness was a single mirror bit (batch 20); over the
  complex numbers it is a whole circle.
- **Relative phase visible.** Rotate one member against another
  and the reading changes: `[1, 1]` and `[1, i]` give different
  Gram matrices. The reading forgets where the family sits on
  the circle, but remembers how its members sit relative to
  each other.

That last split is the bench shape again: absolute position is
gauge, relative phase is data. Honest scope: finite-dimensional
complex linear algebra. Nothing here proves anything about BSD,
RH, or any prize. Ready to file for Turbo's audit under the
standing go.
