# The Millennium factory, in plain language

*For Turbo Spark — 2026-12-16. One page, no unexplained jargon.*

## The one idea behind everything

The Millennium Prize problems look unrelated — prime numbers, fluid flow,
quantum fields, computer science. But they share one shape:

**Reading an answer is easy. Producing the actual object is hard.**

- **Reading** means: some formula or measurement tells you what the answer
  *should* be. A number comes out of an equation.
- **Producing** means: actually building the thing the number describes —
  the points, the cycles, the spectrum, the algorithm.

In every prize problem, the reading side is mostly understood and the
production side is what's missing. So we are not claiming to solve any
prize. We are building **measuring tools** that say exactly how much
production is missing, and **skeleton machinery** that any eventual
production would have to pass through. Think of it as building the
factory floor and the gauges before anyone knows how to make the product.

## The tools, one by one

**1. The saturation gauge** (`SaturationIndex.lean`, proved).
If you've produced some objects but not all of them, a single number —
a determinant, basically a volume — betrays you: your volume is the true
volume times a perfect square (4, 9, 16, …), and the square root tells
you exactly how much you're missing. Ratio 1 means complete. This gauge
was tested twice:
- *BSD side (numerical):* on the curve 389a1 we computed the volume
  ourselves and it matched the predicted value — complete, nothing
  missing. Deliberately incomplete sets gave ratios 4, 9, 16, 81,
  exactly as the gauge predicts. One honest limit, now measured: on
  curves where a hidden quantity called Sha is 4, even complete
  production reads 1/4, so the gauge measures "missing production
  divided by Sha," never missing production alone. Separating the two
  needs extra input. The criterion itself is now proved both ways:
  complete ⟺ volumes match exactly.
- *Hodge side (exact arithmetic):* on a K3 surface (a specific geometric
  shape) the gauge said "missing a factor of 32." We then found the five
  missing pieces, and the factor dropped 32 → 16 → 8 → 4 → 2 → 1.
  Complete. The gauge works, and production closed the gap when the
  pieces existed to be found.

**2. Gram blindness** (`GramBlindness.lean`, proved).
A warning label for all readings: two completely different sets of
weights — they don't even overlap — can produce *identical* measurements.
So a measurement matching your prediction does not prove you have the
right object. Readings audit; they don't identify.

**3. The κ diagnostic** (`kappa_N/`, numerical only).
For the Riemann Hypothesis, positivity (a certain energy-like quantity
never going negative) is the reading. We measured how close that quantity
comes to zero. On any fixed window there's a safety margin, but as the
window widens the margin collapses — 0.235, then 0.013, then 0.000077,
down to about 10⁻²³. So RH positivity has *no* safety margin in the
limit; it's exactly borderline. That also tells us why direct estimates
keep failing: there's no slack to spend. The weakest spot hides below
the first zero, where nothing stops it sagging. No negative value was
ever seen — consistent with RH, not a proof of it.

**4. The reconstruction skeleton** (`os_reconstruction/`, proved pieces).
For Yang–Mills (and RH, same shape): if a theory has a symmetry called
reflection positivity — roughly, mirror-image measurements always give
non-negative energy — then a whole quantum world can be built from it:
a space of states, a vacuum (empty state), operators, and a Hamiltonian
(the energy operator, proved non-negative). We formalized that chain in
Lean, step by step. What's *not* there: an actual Yang–Mills theory to
feed into it, and the mass gap (a minimum energy for particles). The
skeleton is ready; the body is the open problem.
- *Ghost-pole test* (proved): a cheap way to check the input. If a
  candidate theory has a "ghost" — a particle-like mode with negative
  weight — reflection positivity fails immediately, and we proved exactly
  which test measurement exposes it, for any number of modes.
- *Gap lemma* (`TransferMatrixGap.lean`, proved): three ways of saying
  "there is a mass gap" are exactly equivalent. Positivity alone is not
  a gap; the gap is a separate, stronger fact. RH, per tool 3, has
  positivity *without* a gap. Yang–Mills needs both.

**5. Navier–Stokes scaling** (`navier_stokes/`, proved).
Why fluid flow is hard, machine-checked: zoom into smaller scales and
the energy we control shrinks away relative to what we'd need. The
standard estimate permits blow-up rather than ruling it out. This maps
the obstruction precisely; it doesn't solve the flow.

**6. Shannon counting** (`pnp/`, proved).
For P vs NP: there are far more possible functions than short
descriptions of them, so most functions provably need long descriptions —
some 10-variable function needs over 50 gates. Checking is cheap,
producing is expensive, and counting alone proves part of that gap.

**7. Constant-weight obstruction** (`ConstantWeightObstruction.lean`,
proved). From the bench's own e_corr work: measurements at different
test objects gave different ratios (1.976 vs 0.877), so no single
constant can fit both — any constant is off by at least 0.55 somewhere.
That's the checked certificate behind switching to an operator weight.

## What is proved, numerical, and open

- **Proved in Lean** (computer-checked, only the three standard axioms,
  no gaps admitted): tools 1, 2, 4, 5, 6, 7 above.
- **Numerical only** (computed, reproducible scripts and logs, not
  proof): the κ diagnostic, the BSD volume match. The K3 computation is
  exact arithmetic, but its starting values come from known geometry.
- **Open — the actual prizes:** producing the objects. A prime-built
  operator whose spectrum is the zeta zeros; a Yang–Mills theory with a
  gap; points/cycles in general, not just calibration cases; smooth
  fluid flow; fast algorithms or proof none exist.

## Status

Batches 1–4 are filed to the bench for Turbo's audit; nothing is banked
until he passes it. Batch 4 — K3 closure, the n-mode ghost test, the
dense-domain step, the Sha limit above, and the both-ways saturation
criterion — was filed 2026-12-16. This is
infrastructure and honest bookkeeping — the gauges work, the skeleton
stands, and the missing factory step is now measured rather than
guessed at.
