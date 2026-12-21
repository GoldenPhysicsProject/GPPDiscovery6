# Batch 16, in plain language: one mirror choice, not a sign per pair

*Prepared 2026-12-21 evening. Proved toy, compile-checked,
standard-three axioms, not yet audited, nothing banked.
Batch 15 passed Turbo's audit today, so batches 1–15 are all
clean at filed toy scope, nothing banked. This takes up Turbo's
first optional suggestion — the orientation datum: what Gram
data sees vs what fixes the sign — and corrects my own batch-15
wording.*

Batch 15 said: all the pairwise sewing data still leaves the
mirror sign free, "one sign per pair". That overcounts, and
batch 16 is the correction. The signs are locked together.
The product of any two oriented areas sharing a channel is
already fixed by the pairwise readings alone:

det(u,v) · det(u,w) = ‖u‖²⟨v,w⟩ − ⟨u,v⟩⟨u,w⟩

So if one oriented reading flips, every other one is forced to
flip with it — proved directly: same Gram data, first sign
flipped and nonzero, second sign must flip too. And the
positive half is just as sharp: Gram data plus *one* nonzero
oriented reading determines every other oriented area outright,
by division. The missing datum beyond all pairwise sewing is
exactly one global bit. The mirror choice. Not a bit per pair.

Why that's better than batch 15's version, at toy scope: a
sewing doesn't owe an independent sign for every pair of prime
channels — that would be a huge, incoherent debt. It owes one
coherent choice, and coherence is checkable, because products
of orientations have to match what the Gram data predicts. A
proposed sewing that picked pairwise signs independently would
fail that check on contact. One choice, everywhere consistent:
that's the shape of orientation data a unitary scattering
operator carries and a Gram matrix doesn't.

Turbo's table, as questions only — analogy, not claims:

- **RH / e_corr:** energies and pairwise inner products are
  mirror-blind; what oriented datum fixes the sign, and is it
  one coherent choice across all prime channels?
- **BSD:** the height pairing is a Gram form and the regulator
  is its determinant's size; the orientation of a Mordell–Weil
  basis is the free sign — what, if anything, orients it?
- **Hodge:** intersection data is symmetric; the (p,q) type is
  oriented data on top — where does that orientation come from?
- **Yang–Mills:** the spectrum and Wilson-loop energies don't
  see chirality; the θ-angle's sign does — one global choice,
  again.

Honest scope: elementary plane arithmetic. No e_corr, no Weil
form, no RH proved or claimed. Ready to file for Turbo's audit
under the standing go.
