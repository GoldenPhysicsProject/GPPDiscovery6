import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# Shannon counting: most Boolean functions need large circuits

Filed 2026-12-16 for Turbo audit (Millennium batch 3); not banked.

Millennium batch 3, P vs NP barrier piece. What is formalized here,
honestly: the *counting core* of Shannon's circuit lower bound, plus the
abstract diagonalization fact. Not formalized: a genuine circuit syntax
with a completeness theorem (every circuit has a description), polynomial
time, or any of the three barrier theorems (relativization, natural
proofs, algebrization) themselves.

## Circuit descriptions

A description of size `s` over `n` inputs is a sequence of `s` gates.
Each gate chooses

* a binary Boolean operation (`Bool → Bool → Bool`: 16 choices),
* two predecessor indices in `Fin (n + s)` (inputs first, then gates).

Evaluation folds the gates in order over the list of values computed so
far, starting from the inputs; an index pointing at a value not yet
computed reads `false` by default, and the output is the last value.

This is deliberately a *superset* of genuine circuits: a real size-`s`
circuit (gate `i` reading only inputs and earlier gates) is one of these
descriptions, with the same evaluation. So a lower bound against
descriptions is a lower bound against circuits. The converse
representation statement is the part not formalized; it is a statement
about a circuit syntax we do not build here.

## The count

* Descriptions: `(16 * (n + s) ^ 2) ^ s`.
* Boolean functions on `n` variables: `2 ^ (2 ^ n)`.

Hence if `(16 * (n + s) ^ 2) ^ s < 2 ^ (2 ^ n)`, some Boolean function
is computed by no size-`s` description. This is the pigeonhole step of
Shannon counting: descriptions are too few to cover all functions.
Optimizing `s` against `n` (the usual `Ω(2 ^ n / n)` bound) is
arithmetic on top of this and is not done here; a concrete instance
(`n = 10`, `s = 50`) is proved below.
-/

namespace ShannonCounting

/-- A size-`s` circuit description over `n` inputs: `s` gates, each a
binary operation and two predecessor indices. -/
abbrev Desc (n s : ℕ) : Type :=
  Fin s → (Bool → Bool → Bool) × Fin (n + s) × Fin (n + s)

/-- One evaluation step: append the gate's output to the values so far.
Indices not yet computed read `false`. -/
def step {n s : ℕ} (vals : List Bool)
    (gate : (Bool → Bool → Bool) × Fin (n + s) × Fin (n + s)) : List Bool :=
  vals ++ [gate.1 (vals.getD gate.2.1 false) (vals.getD gate.2.2 false)]

/-- The Boolean function computed by a description. -/
def eval {n s : ℕ} (d : Desc n s) : (Fin n → Bool) → Bool :=
  fun x =>
    ((List.ofFn d).foldl step (List.ofFn x)).getD (n + s - 1) false

/-- Number of size-`s` descriptions over `n` inputs. -/
theorem card_desc (n s : ℕ) :
    Fintype.card (Desc n s) = (16 * (n + s) ^ 2) ^ s := by
  simp [Fintype.card_pi, Fintype.card_prod, pow_two]

/-- Number of Boolean functions on `n` variables. -/
theorem card_boolFun (n : ℕ) :
    Fintype.card ((Fin n → Bool) → Bool) = 2 ^ (2 ^ n) := by
  simp [Fintype.card_pi]

/-- Counting obstruction: if every Boolean function on `n` variables is
computed by some size-`s` description, then descriptions must be at
least as numerous as functions. -/
theorem count_le_of_all_computed {n s : ℕ}
    (h : ∀ f : (Fin n → Bool) → Bool, ∃ d : Desc n s, eval d = f) :
    2 ^ (2 ^ n) ≤ (16 * (n + s) ^ 2) ^ s := by
  have hsurj : Function.Surjective (eval (n := n) (s := s)) := by
    intro f
    obtain ⟨d, hd⟩ := h f
    exact ⟨d, hd⟩
  have hle := Fintype.card_le_of_surjective _ hsurj
  rwa [card_desc, card_boolFun] at hle

/-- Shannon counting, existence form: when descriptions are fewer than
functions, some Boolean function is computed by no size-`s`
description — hence (descriptions being a superset of circuits) by no
size-`s` circuit in any syntax that these descriptions cover. -/
theorem exists_not_computed_of_count_lt {n s : ℕ}
    (h : (16 * (n + s) ^ 2) ^ s < 2 ^ (2 ^ n)) :
    ∃ f : (Fin n → Bool) → Bool, ∀ d : Desc n s, eval d ≠ f := by
  by_contra hcon
  push Not at hcon
  exact absurd (count_le_of_all_computed hcon) (not_le_of_gt h)

/-- Concrete instance: some Boolean function on 10 variables is computed
by no description of 50 gates. (The counting bound is far from tight
here; the point is that the inequality is checkable.) -/
theorem exists_not_computed_10_50 :
    ∃ f : (Fin 10 → Bool) → Bool, ∀ d : Desc 10 50, eval d ≠ f := by
  apply exists_not_computed_of_count_lt
  calc (16 * (10 + 50) ^ 2) ^ 50 ≤ (2 ^ 16) ^ 50 := by
        apply pow_le_pow_left₀ (by norm_num)
        norm_num
    _ = 2 ^ 800 := by rw [← pow_mul]
    _ < 2 ^ (2 ^ 10) := by
        apply pow_lt_pow_right₀ (by norm_num)
        norm_num

/-- Abstract diagonalization: any enumerated family of Boolean
sequences misses its diagonal. This is the shape behind
relativization-style diagonal arguments; no machine model, time bound,
or oracle is formalized here. -/
theorem diag_not_mem (f : ℕ → ℕ → Bool) :
    ∀ k, (fun i => !(f i i)) ≠ f k := by
  intro k hk
  have h := congrFun hk k
  simp at h

#print axioms card_desc
#print axioms card_boolFun
#print axioms count_le_of_all_computed
#print axioms exists_not_computed_of_count_lt
#print axioms exists_not_computed_10_50
#print axioms diag_not_mem

end ShannonCounting
