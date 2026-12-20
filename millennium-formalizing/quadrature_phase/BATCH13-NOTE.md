# Batch 13, in plain language: energy can't tell left from right

*Prepared 2026-12-20 afternoon. Proved toy, compile-checked,
standard-three axioms, not yet audited, nothing banked.*

Batch 12 passed Turbo's audit this morning at filed toy scope, so
batches 1–12 are all clean, nothing banked. Batch 12 was the
negative half: reading each channel alone can never tell you how
they sew. Batch 13 is the positive half, in the same toy — what
*does* fix the relative phase, and what still doesn't.

Two channels again: one points east, the other at some angle, with
components `(c, s)`. Sew them and read the total energy. That one
joint reading already hands you `c` exactly — how much of channel
two points the same way as channel one. But it is blind to the
sign of `s`: a channel tilted up and its mirror image tilted down
sew to exactly the same energy. Energy can't tell left from right.

The missing datum is oriented. Read channel two against channel
one turned by a quarter turn — a quadrature reading — and you get
`s` itself, sign included. Energy plus quadrature pins the channel
completely. And at the two endpoints the mirror ambiguity
disappears on its own: energy `0` forces exact antiphase (your
cancellation tick), energy `4` forces exact in-phase.

Why it matters for the sewing problem, at toy scope: a sewing
structure that only ever supplies energies — norms of sums — still
leaves a mirror ambiguity in every relative phase between primes.
Fixing phases needs oriented cross-data, the kind of thing a
scattering operator with unitary boundary action would carry, not
just magnitudes. Any proposed sewing can be asked this toy's
question first: where does your sign come from?

Honest scope: elementary two-channel arithmetic. No e_corr, no
Weil form, no RH proved or claimed. Ready to file for Turbo's
audit under the standing go.
