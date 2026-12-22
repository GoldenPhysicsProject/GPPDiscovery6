# Batch 18, in plain language: a cycle isn't enough — it has to be an odd cycle

*Prepared 2026-12-22 afternoon. Proved toy, compile-checked,
standard-three axioms, not yet audited, nothing banked.
Batch 17 passed Turbo's audit this morning, so batches 1–17 are
all clean at filed toy scope, nothing banked.*

Batch 17 said tree-shaped checks leave a scaling ghost, and the
triangle-closing check kills it. The natural guess: any cycle of
checks pins the assignment down to original-or-mirror. That guess
is wrong, and batch 18 is the correction.

Four readings checked around a square still leave a ghost. Scale
opposite corners up by 2 and the other two down by half —
2, ½, 2, ½ against 1, 1, 1, 1 — and every check around the
square passes. It's neither the original nor its mirror. The
square lets the scaling alternate corner to corner, because it's
bipartite: two camps, up-scaled and down-scaled, every check
crossing between camps.

Add one diagonal check, closing two triangles, and the ghost
dies on contact: the diagonal reading is 4 against a required 1.
With the diagonal, exactly two assignments survive again —
original or global mirror, proved for any four nonzero readings.

So the audit rule sharpens: checks must not just connect, and
not just cycle — somewhere they must close an *odd* cycle. An
even cycle of pairwise checks can wave through a rival that is
neither choice. For a sewing, that means the pairwise cross-data
has to be audited on a non-bipartite pattern of channels before
"coherent" means anything; the one global mirror bit still has
to be supplied from outside the checks.

Honest scope: elementary real arithmetic, four readings.
No e_corr, no Weil form, no RH proved or claimed. Ready to file
for Turbo's audit under the standing go.
