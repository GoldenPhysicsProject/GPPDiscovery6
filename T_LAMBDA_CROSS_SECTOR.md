# T_λ cross-sector terms: present, but they do not close D

Local result, not banked. Turbo audits firsthand.

## Question

Turbo's NEXT after the banked finite sector-mixing verdict: (1) does the modulation-side form `Q(f) = W(autocorr f · 2cos²(λ·))` have any cross-sector term, computed for `f` spanning `{1,4}` and `{2,4}`? (2) If yes, construct the coupling that closes the `n=4` gap `D` at both `λ=0.7` and `λ=1.3`, or prove positivity/self-adjointness blocks it.

## Cross-sector terms exist

In the sector/bump abstraction, with sector bumps centred at `log n`, bump autocorrelation `Aφ`, `Aφ(0)=1`, and `αφ = (∫φ)²`, a pair with ratio `k` and lag `d = log k` contributes

`K_λ(d) = w_λ(k) [ αφ (4 cosh(d/2) − 2e^(−d/2)/(1 − e^(−2d))) − 2Λ(k)/√k ]`,

where `w_λ(k) = 2cos²(λ log k)`. The bracket is the pole kernel, the archimedean kernel, and the prime `Λ` term at the sector lag.

- `{1,4}`: `K_λ(log 4) = w_λ(4) [ αφ · 59/15 − log 2 ]`.
- `{2,4}`: `K_λ(log 2) = w_λ(2) [ αφ · 5√2/3 − √2 log 2 ]`.

Gram weighting confirmed: the formula weights a pair by its ratio `k`, so the `{2,4}` entry `G_24` carries `w_λ(2)` (reading A), not `w_λ(4)`. In the discrete sector abstraction `αφ = 1`, these are `≈ 3.2402 · w_λ(4)` and `≈ 1.3767 · w_λ(2)`, both nonzero. They cannot both be cancelled by bump shape: cancelling the first needs `αφ = 15 log 2 / 59 ≈ 0.1763`, cancelling the second needs `αφ = 3 log 2 / 5 ≈ 0.4159`. In the narrow-bump limit the prime terms alone remain. So `Q` is not diagonal, and `T_λ² = diag(w_λ)` is not forced outright.

## Coupling does not close D

Closing `D` would require `(T_λ²)_44` to equal the Hecke weight `h_4(λ) = w_λ(4) + D(λ)`: `1.00813285865` at `λ=0.7` and `0.0651233755808` at `λ=1.3`. Pinned form: the identity `‖T_λ f‖² = Q(f)` on `f = e_4` fixes `(T_λ²)_44 = Q(e_4) = w_λ(4)` in the banked sector normalisation. Cross couplings are off-diagonal entries of `T_λ²`; they do not change its `44` entry. Since `D(λ) ≠ 0` at both `λ=0.7` and `λ=1.3`, `(T_λ²)_44 = w_λ(4) ≠ w_λ(4) + D(λ)` at both values, so couplings cannot close the gap at either value. (The earlier sum-of-squares phrasing conflated `T_44²` with `(T²)_44` and is withdrawn; the pinned statement is stronger.)

Finite-sector PSD checks are separate: with the literal bump diagonal, narrow bumps make the diagonal large while `K_λ` stays bounded, so small finite checks can be PSD. That does not prove global positivity. Global `Q(f) ≥ 0` for all test `f` is exactly `MI(λ)`, hence ARP/RH strength and still open.

## Labels

Cross term computed exactly in the sector/bump abstraction; the diagonal `T_λ² = diag(w_λ)` assumption is refuted; Hecke `D`-closure by coupling is blocked in the banked normalisation; W-side `T_λ` existence remains equivalent to the open positivity `MI(λ)`/ARP. MI(λ) positivity, ARP, and RH remain open.
