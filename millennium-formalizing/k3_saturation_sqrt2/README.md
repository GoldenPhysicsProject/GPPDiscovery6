# K3 saturation, second calibration — Kum(E × E), E CM by ℤ[√−2]

Filed 2026-12-16 for Turbo audit (Millennium batch 6); not banked. Exact arithmetic only.
Reproduce: `python3 k3_saturation_sqrt2.py`
(output in `k3_saturation_sqrt2.log`, rerun byte-identical).

Plain version: same measuring tool as the first K3 calibration, pointed
at a different surface where the obvious divisor classes do **not**
finish the job. The tool says exactly how much is missing: a factor
32, dropping to 8 after adding two glue classes — still incomplete.

## Result

`E` = elliptic curve with CM by `ℤ[√−2]`, `a = [√−2] ∈ End(E)`,
`A = E × E`, `X = Kum(A)` (Kummer K3).

- `disc NS(X) = −32` (pinned below; first calibration was −16).
- Produced set: 16 exceptional curves `e_p` plus strict transforms
  `C_1..C_4` of `F1 = E×{0}`, `F2 = {0}×E`, diagonal `D`, graph `G`
  of `a`. All 20 are `(−2)`-curves, but unlike the `E_i` case they are
  not pairwise disjoint: `C_D · C_G = 1`.
- `det Gram_produced = −32768`, signature `(1,19)` (exact, script).
- Ratio `(−32768)/(−32) = 1024 = 32²`: produced sublattice has
  **index m = 32 in NS(X)** — production incomplete, quantified.
- Adjoining two even-eight glue classes `g[y2=0]`, `g[y2=1]` drops
  the index `32 → 16 → 8` (script, exact). Still incomplete; three
  more independent order-2 glue classes would be needed to saturate.

## Pinning disc NS(X) = −32

Labels: **[derived]** proved here from stated inputs;
**[standard]** textbook fact; **[literature]** cited theorem.

1. **[derived] NS(A) Gram.** `F1, F2, D, G` are elliptic curves on `A`,
   `K_A = 0`, so self-intersections are 0 by adjunction. Pairwise:
   `F1·F2 = F1·D = F2·D = F2·G = 1` (one transverse point each);
   `F1·G = deg(a) = Norm(√−2) = 2` (points `(x,0)` with `ax = 0`);
   `D·G = deg(1−a) = Norm(1−√−2) = 3`. Gram (script):
   ```
   [0 1 1 2; 1 0 1 1; 1 1 0 3; 1 1 3 0],  det = −8, signature (1,3).
   ```
   (First-pass trap, recorded: `F1·G = 2`, not 1 — the graph meets
   `E×{0}` in `ker a`, of order `deg a = 2`.)
2. **[derived] These four saturate NS(A).** `h^{1,1}(A) = 4`
   [standard], so `ρ(A) = 4` and the four classes have finite index
   `k` in `NS(A)` with `disc NS(A) = −8/k²`, so `k ∈ {1, 2}`.
   `T_A` is even [standard: primitive complement in even unimodular
   `H²(A,ℤ)`], rank 2, positive definite, `disc T_A = |disc NS(A)|`.
   If `k = 2`, `disc T_A = 2`; but an even rank-2 Gram matrix
   `[[2a,b],[b,2c]]` has determinant `4ac − b² ≡ 0 or 3 (mod 4)`,
   never 2. Hence `k = 1`, `disc NS(A) = −8`, `disc T_A = 8`.
3. **[derived] T_A ≅ diag(2,4).** Even, positive definite, det 8.
   Minkowski-reduced `[[2a,b],[b,2c]]`, `a ≤ c`, `|b| ≤ a`
   [standard]: `8 = 4ac − b² ≥ 3a²` forces `a = 1`; then
   `b² = 4c − 8` with `|b| ≤ 1` forces `b = 0`, `c = 2`.
4. **[literature] T_X = T_A(2)**, `ρ(X) = ρ(A) + 16 = 20`
   (Garbagnati–Sarti, Prop. 2.6, https://arxiv.org/pdf/1305.3514 —
   same citation as first calibration). So `T_X ≅ diag(4,8)`,
   `disc T_X = 32`, and `disc NS(X) = −32` by primitive-complement
   discriminant equality [standard] and signature `(1,19)` sign.

Cross-check **[literature + arithmetic]**: `NS(X)` is an overlattice
of `NS(A)(2) ⊕ K` of index `2^{ρ(A)} = 16`, `disc K = 2⁶`,
`|det NS(A)(2)| = 2⁴·8 = 128`, so
`|disc NS(X)| = (128 · 64)/16² = 32`. ✓

## Produced Gram matrix

Same quotient computation as the first calibration [derived there]:
`e_p · C_j` = incidence of `p ∈ A[2]` on the `j`-th curve, and
`2(C_i·C_j) = D_i·D_j − |S_i ∩ S_j|`.

New input: the action of `a` on `E[2]`. **[derived]** `a² = [−2]`, so
`a` is nilpotent mod 2; `a` does not kill `E[2]` (else `a = 2b` for
some endomorphism `b`, making `Norm(a)` divisible by 4, but
`Norm(a) = 2`). A nonzero nilpotent on `𝔽₂²` is conjugate to
`(x1,x2) ↦ (0,x1)`, which is the script's coordinate choice.

Script computes `BᵀB` with diagonal 4, off-diagonal 1 except
`|S_{F1} ∩ S_G| = 2` (the kernel of `a` on `E[2]`), giving
`C`-block `= −2I₄ + (E_{34} + E_{43})`: all `(−2)`-curves, with the
single extra intersection `C_D · C_G = 1`. Full Gram det `−32768`.

## Partial glue (still incomplete)

`g_M = (1/2)Σ_{p∈M} e_p` for `M = {y2=0}` and `M = {y2=1}`.
**[derived, same argument as calibration step 2]** Each `M` is the
union of the 2-torsion sets of two parallel translates of `F1`
(by `t = (0,0),(1,0)` resp. `(0,1),(1,1)` in `y`-coordinates), and
`g_M = 2f_1 − C_t − C_{t'} ∈ NS(X)` where `f_1` is the rational
pullback class of `F1`. Adjoining each replaces a pivot basis vector
at coefficient `1/2` (supports disjoint, so the second pivot is
untouched by the first), and the script recomputes the exact Gram
determinant: `−32768 → −8192 → −2048`, index `32 → 16 → 8`.

## Scope

- This is a second calibration of the saturation audit, on a surface
  with different discriminant (−32 vs −16) and different produced
  geometry (`C_D·C_G = 1`), where production is left deliberately
  incomplete: index 32, then 8 after partial glue. The audit
  quantifies the gap at every stage; it does not close it.
- `ρ(X) = 20` and `disc NS(X)` are inputs from CM/period data via
  `T_X`, as before: the test audits saturation at fixed rank.
- Nothing here proves Hodge in general. The missing classes are
  Kummer glue, supplied by geometry a general Hodge class lacks.
