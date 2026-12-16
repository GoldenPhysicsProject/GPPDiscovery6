# K3 saturation computation, step 1 — Kum(E_i × E_i)

Filed 2026-12-16 for Turbo audit (step 1 in batch 3, step 2 closure
in batch 4, with `k3_saturation_step2.py` + log filed in batch 4);
audited PASS at calibration scope; not banked. Exact arithmetic only.
Reproduce: `python3 k3_saturation.py` (output in `k3_saturation.log`).

## Result

For `X = Kum(A)`, `A = E_i × E_i`, `E_i = ℂ/(ℤ + iℤ)`:

- `disc NS(X) = -16` (pinned below; not from memory).
- Produced set: 16 exceptional curves `e_p` plus strict transforms
  `C_1..C_4` of `F1 = E_i×{0}`, `F2 = {0}×E_i`, diagonal `D`, graph `G`
  of multiplication by `i`. All 20 are `(-2)`-curves.
- `det Gram_produced = -16384`, signature `(1,19)` (exact, script).
- Ratio `(-16384)/(-16) = 1024 = 32²`, so by the saturation/index lemma
  (`../SaturationIndex.lean`) the produced sublattice has **index
  m = 32 in NS(X)**. The square test passes; saturation does **not**
  hold for this set alone. This corrects the design note's hope that
  the standard generators might already saturate: they miss exactly a
  factor 32 worth of glue/divisibility classes.

## Pinning disc NS(X) = -16

Labels: **[derived]** = proved here from stated inputs;
**[standard]** = textbook fact; **[literature]** = cited theorem.

1. **[derived] NS(A) Gram.** `F1, F2, D, G` are elliptic curves on the
   abelian surface `A` with `K_A = 0`, so each has self-intersection 0
   by adjunction. Pairwise: `F1·F2 = F1·D = F1·G = F2·D = F2·G = 1`
   (one transverse point each), and `D·G = deg(1-i) = Norm(1-i) = 2`.
   Gram matrix (script):
   ```
   [0 1 1 1; 1 0 1 1; 1 1 0 2; 1 1 2 0],  det = -4, signature (1,3).
   ```
2. **[derived] These four saturate NS(A).** `h^{1,1}(A) = 4`
   [standard], so `ρ(A) ≤ 4`; four independent classes give `ρ(A) = 4`
   and finite index `k` in `NS(A)`, with `disc NS(A) = -4/k²`, so
   `k ∈ {1, 2}`. `NS(A)` is primitive in the even unimodular
   `H²(A,ℤ)` [standard], so `|disc T_A| = |disc NS(A)|` for the
   rank-2 positive-definite transcendental lattice `T_A`, which is even.
   If `k = 2` then `disc T_A = 1`, but an even rank-2 Gram matrix
   `[[2a,b],[b,2c]]` has determinant `4ac - b² ≡ 0 or 3 (mod 4)`,
   never 1. Hence `k = 1`, `disc NS(A) = -4`, `disc T_A = 4`.
3. **[derived] T_A ≅ diag(2,2).** Even, positive definite, det 4.
   In a Minkowski-reduced basis `[[2a,b],[b,2c]]` with `a ≤ c`,
   `|b| ≤ a` [standard]: `4 = 4ac - b² ≥ 3a²` forces `a = 1`, then
   `b² = 4c - 4` with `|b| ≤ 1` forces `b = 0`, `c = 1`.
4. **[literature] T_X = T_A(2).** The Kummer construction multiplies
   the transcendental intersection form by 2; also
   `ρ(Km(A)) = ρ(A) + 16 = 20`. See e.g. Garbagnati–Sarti,
   *Kummer surfaces and K3 surfaces with (ℤ/2)⁴ symplectic action*,
   Prop. 2.6: https://arxiv.org/pdf/1305.3514
   Hence `T_X ≅ diag(4,4)`, `disc T_X = 16`. This matches the direct
   literature value: Hulek–Schütt, *Arithmetic of singular Enriques
   surfaces*, name `Km(E_i × E_i)` with transcendental form
   `diag(4,4)`: https://arxiv.org/html/1002.1598v1
5. **[derived] disc NS(X) = -16.** `NS(X)` and `T_X` are primitive
   orthogonal complements in the unimodular K3 lattice [standard], so
   `|disc NS(X)| = disc T_X = 16`; sign is `(-1)^{19}` from signature
   `(1,19)`.

Cross-check **[literature + arithmetic]**: `NS(X)` is an overlattice of
`NS(A)(2) ⊕ K` of index `2^{ρ(A)} = 16` (same Prop. 2.6), where `K` is
the Kummer lattice, `disc K = 2⁶` (primitive closure of the exceptional
classes; the `e_p` alone generate a lattice of det `(-2)^{16} = 2^{16}`,
index 32 in `K`). `|det NS(A)(2)| = 2⁴·4 = 64`, so
`|disc NS(X)| = (64 · 64) / 16² = 16`. ✓ Consistent.

## Produced Gram matrix

Let `p: Ã → A` blow up the 16 two-torsion points and
`q: Ã → X` be the quotient by the lifted involution (degree 2,
branched over the exceptional divisors `E_p`, with `q* e_p = 2E_p`).
Each `D_j ∈ {F1,F2,D,G}` is `(-1)`-invariant, meeting `A[2]` in a
4-point set `S_j`; its strict transform `C_j ⊂ X` satisfies
`q* C_j = p*D_j − Σ_{p∈S_j} E_p`. Hence **[derived]**:

- `e_p · C_j = 1` if `p ∈ S_j`, else 0;
- `2(C_i · C_j) = D_i · D_j − |S_i ∩ S_j|`.

The script enumerates `A[2] ≅ 𝔽₂⁴` (multiplication by `i` swaps the
coordinates of each `E_i[2]` factor over `𝔽₂`) and computes
`|S_i ∩ S_j|` = `BᵀB` with diagonal 4, off-diagonal 1 except
`|S_D ∩ S_G| = 2` (the points `0` and `((1+i)/2, (1+i)/2)`).
Therefore the `C`-block is `(G_A − BᵀB)/2 = -2I₄`: the four strict
transforms are pairwise disjoint `(-2)`-curves, and the full produced
Gram is `[-2I₁₆, B; Bᵀ, -2I₄]` with det `-16384`, signature `(1,19)`.

## Interpretation / next step

- The audit works as designed: ratio is an exact square, and `m = 32`
  quantifies the missing production. Nothing here proves Hodge; it
  measures the saturation gap for an explicit produced set on a case
  where `ρ` and `disc NS` are known independently.
- Step 2: adjoin glue classes — Kummer even-set half-sums
  `(1/2)Σ_{p∈M} e_p` (generating `K` over the `e_p`, index 32) and
  pullback halves combining `C_j` with exceptional sums — recompute
  the index after each adjunction, target `m = 1`. Which glue classes
  are needed, and in what order the index drops, is the concrete
  production content the audit forces.
- Caveat: `ρ(X) = 20` and `disc NS(X)` are inputs from period/CM data
  via `T_X`; the test audits saturation at fixed rank, not the rank.

## Step 2 (2026-12-16): glue classes adjoined, index 32 → 1

Reproduce: `python3 k3_saturation_step2.py`
(output in `k3_saturation_step2.log`, rerun byte-identical;
step 1 script/log also rechecked unchanged).

### The glue classes

Coordinates `p = (x1,x2,y1,y2) ∈ A[2] ≅ 𝔽₂⁴` as in step 1. For a
coordinate hyperplane `M ⊂ A[2]` (8 points) put

```
g_M = (1/2) Σ_{p∈M} e_p .
```

Five are adjoined, in this order: `g[y2=0]`, `g[y2=1]`, `g[y1=0]`,
`g[x2=0]`, `g[x1=0]`. Each has norm `-4`, integral pairings with the
produced basis (script: pairings with `e_p ∈ {0,-1}`, with `C_j` as
printed), and pairwise glue pairings `-2` except
`g[y2=0]·g[y2=1] = 0` (disjoint supports). So the generated lattice
stays integral and even at every step (asserted in script).

**Why `g_M ∈ NS(X)` [derived].** Each `M` above is the disjoint union
of the 2-torsion point sets of two parallel translates of `F1` or `F2`
by 2-torsion points, e.g. `M = {y2=0}` is `E_i×{0}` ∪ `E_i×{(1,0)}`
in `(y1,y2)` coordinates. Let `f_1 = C_1 + (1/2)Σ_{p∈S_1} e_p` be the
rational pullback class of `F1` (step 1 notation; `f_1·f_1 = 0`,
`2f_1 ∈ L_0`). A translate `D_t = E_i×{t}`, `t ∈ E_i[2]`, is
`(-1)`-invariant, algebraically equivalent to `F1`, and meets `A[2]`
in 4 points `S_t`; the same quotient computation as step 1 gives its
strict transform class `C_t = f_1 − (1/2)Σ_{p∈S_t} e_p` [derived, same
input as step 1]. For two translates with `S_t ⊔ S_{t'} = M`:

```
C_t + C_{t'} = 2f_1 − g_M,   so   g_M = 2f_1 − C_t − C_{t'} ∈ NS(X),
```

since `2f_1 = 2C_1 + Σ_{S_1} e_p ∈ L_0`. Same argument with `F2`
translates for the `x`-hyperplanes. Note the pullback halves `f_j`
themselves are *not* integral classes (e.g. `f_1·C_2 = 1/2`); only
these translate combinations land in `NS(X)`. These `g_M` are the
Kummer even-eight half-sums for these particular even eights.

### Index progression (exact, script)

Each adjunction replaces one basis vector (pivot coefficient `±1/2`,
so the new basis generates exactly the old lattice plus the glue
class) and the 20×20 Gram determinant is recomputed from coordinates:

| step | adjoined | det Gram | ratio to disc NS(X) | index m |
|---|---|---|---|---|
| 0 | — (produced 20) | −16384 | 1024 = 32² | 32 |
| 1 | g[y2=0] | −4096 | 256 = 16² | 16 |
| 2 | g[y2=1] | −1024 | 64 = 8² | 8 |
| 3 | g[y1=0] | −256 | 16 = 4² | 4 |
| 4 | g[x2=0] | −64 | 4 = 2² | 2 |
| 5 | g[x1=0] | −16 | 1 = 1² | 1 |

Final basis: the 5 glue classes, 11 remaining `e_p`, and `C_1..C_4`.
The generated lattice is integral, even, contained in `NS(X)` (every
generator is a divisor class), and has determinant `-16 = disc NS(X)`;
by the saturation/index lemma it **equals `NS(X)`**. Saturation
achieved: the audit's predicted missing factor 32 is exactly five
independent order-2 glue classes, each halving the index.

### Scope

This closes the calibration example: produced set + explicitly
geometric glue = full `NS(X)`, with the index tracked exactly at each
step. It does not prove Hodge in general — `ρ(X) = 20` and
`disc NS(X)` remain inputs from period/CM data (step 1), and the glue
classes here come from the Kummer geometry, which is exactly the
production input a general Hodge class lacks. What it certifies is
that the saturation audit is sharp: it predicted `m = 32`, and five
named divisor classes account for all of it, no more, no less.
