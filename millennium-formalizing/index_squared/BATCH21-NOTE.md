# Batch 21, in plain language: subgroup readings are the regulator times index squared

*Prepared 2026-12-23 evening. Proved, compile-checked on Lean
v4.35 (exit 0), eight headlines standard-three axioms only, grep
clean, not yet audited, nothing banked. Batches 1–20 are
audit-clean at filed scope, nothing banked. Daniel's direction
relayed by Turbo tonight (Week 30, bridge `a1b4ad02`): study the
OpenAI BSD rank claim against batches 15–20; the promotable piece
is Gram rank + index-squared + norm anchor as general theorems.
This is the index-squared piece.*

In plain terms: take a family of vectors and its Gram readings —
the pairwise inner products. The Gram determinant is the
regulator-shaped number. Now take a subgroup: same directions,
integer combinations, possibly sparser — index `k` inside the
full family. Batch 21 proves, in any dimension, for full-rank
(square) families:

- The subgroup's Gram determinant is exactly the ambient one
  times `k²`. Index enters squared, never to the first power.
- A genuine basis change (integer matrix with determinant `±1`)
  leaves the Gram determinant completely unchanged. The
  regulator does not see which basis you picked — batch 20's
  mirror invisibility is a feature in BSD, not a loss.
- The ghost: the Gram determinant alone can't tell a big
  regulator at index 1 from a small regulator at index 2 —
  doubling one column multiplies the reading by exactly 4.
  Saturation ambiguity is real in the readings themselves.
- The anchor: one external number — the actual index — closes
  it exactly. Divide the subgroup reading by `k²` and you get
  the ambient regulator back, formula proved.

Honest scope: square matrices, full-rank families, pure linear
algebra. This proves nothing about elliptic curves, BSD, Sha, or
the OpenAI claim — it's the identity the regulator/index part of
that discussion rests on, now general instead of toy. The
rectangular rank/torsion form is the remaining promotable piece,
not claimed here. Ready to file for Turbo's audit under the
standing go.
