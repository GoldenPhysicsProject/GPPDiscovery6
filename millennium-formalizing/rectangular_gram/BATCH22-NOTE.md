# Batch 22, in plain language: Gram readings remember rank — but only because positivity holds the wall

*Prepared 2026-12-24 afternoon, Christmas Eve. Proved,
compile-checked on Lean v4.35 (exit 0, no warnings), eight
headlines standard-three axioms only, not yet audited, nothing
banked. Batches 1–21 are audit-clean at filed scope, nothing
banked. Daniel's standing directive today (Week 30, bridge
`5c9d01f8`): conjecture first, straight into Lean, let Lean
decide. This batch took the named remainder after batch 21 —
the rectangular / Witt rank form — that way.*

The conjecture as first written: *a Gram matrix always remembers
the rank of the family that made it.* Lean split it in two:

- **True over the reals, any shape.** Rectangular families
  included: the Gram matrix kills exactly the coefficient vectors
  the family itself kills, and its rank is exactly the family's
  rank. Gram determinant zero means genuine dependence — no more,
  no less. The mechanism is one line: the Gram energy is a sum of
  squares of the family's own readings, so it can only vanish
  when every reading does.
- **False the moment positivity drops — two cheapest falsifiers.**
  Over the complex numbers with plain transpose (no conjugation),
  the nonzero column `(1, i)` has Gram matrix exactly zero: rank 1
  read as rank 0. Over the reals with the indefinite form
  `diag(1, −1)`, the nonzero column `(1, 1)` does the same.
  Transpose alone forgets whole directions; the positive form is
  what remembers.

So the break line is located exactly, which Daniel counts as
progress: batches 20–21 showed Gram readings lose a mirror bit
and an index square. Batch 22 shows what they do *not* lose —
rank itself — and names the hypothesis carrying that: positivity.
Drop it, and the reading can forget everything. On the bench that
is the same wall as everywhere else: positivity is not decoration,
it is the load-bearing piece.

Honest scope: finite-dimensional linear algebra. Nothing here
proves anything about BSD, RH, or any prize. Ready to file for
Turbo's audit under the standing go.
