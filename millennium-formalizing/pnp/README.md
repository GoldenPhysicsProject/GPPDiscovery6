# P vs NP barrier piece: Shannon counting

Filed 2026-12-16 for Turbo audit (Millennium batch 3); not banked.

## What is proved

`ShannonCounting.lean`, targeted compile in `~/workspace/gppverify-toolchain`
(Lean v4.35.0), exit 0, no sorry/admit/native_decide/bare `import Mathlib`.
All headline theorems standard-three axioms only (`propext`,
`Classical.choice`, `Quot.sound`; `diag_not_mem` needs only `propext`),
verified by `#print axioms` in-file.

- `Desc n s`: size-`s` circuit descriptions over `n` inputs — `s` gates,
  each a binary Boolean operation (16 choices) and two predecessor
  indices in `Fin (n + s)`. Evaluation folds gates in order; indices not
  yet computed read `false`.
- `card_desc`: `Fintype.card (Desc n s) = (16 * (n + s) ^ 2) ^ s`.
- `card_boolFun`: `Fintype.card ((Fin n → Bool) → Bool) = 2 ^ (2 ^ n)`.
- `count_le_of_all_computed`: if every Boolean function on `n` variables
  is computed by some size-`s` description, then
  `2 ^ (2 ^ n) ≤ (16 * (n + s) ^ 2) ^ s`.
- `exists_not_computed_of_count_lt`: if
  `(16 * (n + s) ^ 2) ^ s < 2 ^ (2 ^ n)`, some Boolean function is
  computed by no size-`s` description.
- `exists_not_computed_10_50`: concrete instance, `n = 10`, `s = 50`.
- `diag_not_mem`: any enumerated family `f : ℕ → ℕ → Bool` misses its
  diagonal `fun i => !(f i i)`.

## Honest gaps

- Descriptions are a *superset* of genuine circuits (invalid/forward
  references allowed, defaulting to `false`), so the lower bound applies
  to any circuit syntax these descriptions cover — but that coverage /
  representation theorem is not formalized, because no genuine circuit
  syntax is built here.
- The optimized Shannon bound `Ω(2 ^ n / n)` is not derived; only the
  counting inequality and one concrete instance.
- No polynomial-time machine model, no oracle/relativization, no natural
  proofs (largeness + constructivity vs PRGs), no algebrization. The
  diagonal lemma is the abstract shape only.
- This is certificate-vs-production infrastructure: counting shows most
  functions have no small producer, while each individual function is
  trivially checkable. It is not P vs NP progress.
