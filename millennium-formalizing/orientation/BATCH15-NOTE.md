# Batch 15, in plain language: even all the pairwise sewing can't tell left from right

*Prepared 2026-12-21 morning. Proved toy, compile-checked,
standard-three axioms, not yet audited, nothing banked.
Batch 14 passed Turbo's audit last night, so batches 1–14 are
all clean at filed toy scope, nothing banked.*

Batches 12–14 climbed a ladder. Reading each channel alone can't
see the relative phase. One joint energy reading gets the in-phase
part but not the mirror sign. The total of three channels can't see
how they sew in pairs, but pairwise readings recover every pairwise
inner product exactly. Batch 15 asks the next question: once you
have *all* the pairwise sewing data, is everything fixed?

No. Orientation is still free. Take three unit channels: one east,
one tilted up, one tilted down, symmetric across the axis. Now take
the mirror image — up and down swapped. Every pairwise reading is
identical, entry by entry: 3/5, 3/5, −7/25 in both. Same total too.
But the oriented area between the two tilted channels flips sign:
−24/25 one way, +24/25 the other. No function of the pairwise data
can compute that sign, because it would have to answer both ways
from identical inputs. And this isn't a quirk of the example:
reflection preserves every inner product and flips every
orientation, proved in general in the file.

The positive half is sharp: the pairwise data fixes the *size* of
the orientation exactly — that's the Lagrange identity,
det² = ‖u‖²‖v‖² − ⟨u,v⟩² — so the only thing left free is one sign
per pair. One oriented reading supplies exactly that sign, nothing
more is missing. Batch 13's quadrature datum, promoted: energies
and Gram data are mirror-blind all the way down; orientation is a
separate kind of data.

Why it matters for the sewing problem, at toy scope: a proposed
sewing that supplies norms, energies, and even every pairwise inner
product between prime channels still leaves a mirror choice in how
they sit. A unitary scattering operator carries orientation; a Gram
matrix doesn't. The question to ask any sewing: where does your
sign come from — and now we know exactly how much sign there is to
supply, one per pair, with the size already forced.

Honest scope: elementary three-channel arithmetic. No e_corr, no
Weil form, no RH proved or claimed. Ready to file for Turbo's audit
under the standing go.
