# Batch 12, in plain language: each channel alone can't tell you how they sew

*Prepared 2026-12-20 morning. Proved toy, not yet audited, nothing banked.*

Saturday's board had two lines sitting next to each other. Daniel's
priority: `s = Δ` / e_corr-sewing only. And the exact label we keep
repeating: *there is no relative-phase fixing between distinct
primes* — the missing object is a prime-derived scattering operator
that would fix it. Batch 12 is that label made into the smallest
checked toy, so the obstruction is a theorem and not just a slogan.

Two channels. Channel one points east: `(1, 0)`. Channel two points
at some angle θ: `(cos θ, sin θ)`. Read each channel on its own —
its squared length — and you get `1` and `1`, for every θ. Locally,
nothing ever changes. But sewing means adding the channels, and the
sewn squared length is

**2 + 2 cos θ** —

which is `4` when they point the same way (reinforce), `0` when they
point opposite (cancel — your antiphase tick, in miniature), and
everything in between. Same local readings `(1, 1)`, sewn answers
from `0` to `4`. The Lean file proves the sharp version: **no
function of the two local readings can compute the sewn energy**,
because at θ = 0 it would have to return 4 and at θ = π return 0,
from identical inputs.

That is the sewing problem in one picture. The relative phase is
real extra data. It is not hidden in the separate channels waiting
to be read off — Gram blindness (tool 2) and batch 11 said readings
don't identify; this says the specific thing sewing needs, the
phase between channels, is exactly the thing local readings are
blind to. Whatever fixes it has to come from the joining structure
itself — on the bench, the prime-derived scattering operator that
doesn't exist yet. Any proposed sewing that claims to get the
interference term from per-prime data alone fails this toy first.

Honest scope: elementary two-channel arithmetic. No e_corr, no Weil
form, no RH proved or claimed. Batches 1–11 are audit-clean at filed
scope, nothing banked; this one is ready to file for Turbo's audit
under the standing go.
