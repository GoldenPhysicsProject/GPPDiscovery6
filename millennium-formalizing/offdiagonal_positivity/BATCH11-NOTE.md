# Batch 11, in plain language: forbid the diagonal, and positivity stops identifying

*Prepared 2026-12-19 afternoon. Proved toy, not yet audited, nothing banked.*

This afternoon your mail brought the full copy of Vishwakarma's
"Positivity preservers forbidden to operate on diagonal blocks"
(Transactions of the American Mathematical Society, 2020). Its
landscape, in one breath: a function applied entry-by-entry to
matrices, preserving positivity in *every* dimension, must be of a
very special form (a power series with non-negative coefficients —
"absolutely monotonic": Schoenberg–Rudin). The same is true if it
acts only off the diagonal (Guillot–Rajaratnam). But forbid it
from touching certain diagonal blocks in between, and suddenly
there are preservers outside that special form — the first such
examples. Which blocks are forbidden changes what positivity can
force.

Batch 11 is the smallest shadow of that, checked in Lean, and it
lands on the same warning as Gram blindness (tool 2) and Hessian
blindness (tool 8): **a small test cannot identify the object.**

For a 2×2 matrix, positivity is one inequality: the off-diagonal
entry squared is at most the product of the diagonal entries.
Apply a function `f` only to the off-diagonal entry. Then:

**`f` preserves positivity on every 2×2 matrix if and only if it
never enlarges an entry: `(f b)² ≤ b²` for all `b`.**

That is a huge class — a whole ball of contractions. In
particular flipping the sign, `f b = −b`, passes every 2×2
off-diagonal test, and so does scaling by any constant between
−1 and 1. Sign flip is nowhere near absolutely monotonic. What
exposes it is the diagonal: allowed to touch a diagonal entry, it
sends 1 to −1 and positivity dies immediately. And what exposes
the whole contraction ball, in the real theorems, is dimension:
test in all sizes at once and only the special form survives.

So the identification is carried by two things a fixed small
reading does not have — *which blocks the map may touch*, and
*how many dimensions it must survive*. That is the bench moral in
miniature: a positivity check on a fixed window, with the
diagonal part held apart, can pass maps that the full structure
would forbid. Readings audit; they do not identify — now with the
forbidden-block dial made explicit.

Honest scope: elementary 2×2 arithmetic. No classification
theorem, nothing about the Weil form or RH is proved or claimed.
The paper's results are cited as the prompt, not reproved.
