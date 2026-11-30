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

## Bump-width crossover

For the Gaussian \(L^2\)-normalised bump family, under reading A (\(G_{24}\) carries \(w_\lambda(2)\)), the crossover widths for the \(\{1,2,4\}\) Gram are:

- \(\lambda=0.7\): \(\varepsilon^*=0.03145812308\), with \(D=1.671087051\), \(K_2=-1.122724455\), and \(K_4=-0.162475993\); the crossing is on the symmetric branch.
- \(\lambda=1.3\): \(\varepsilon^*=0.1236674845\), with \(D=0.108462087\), \(K_2=0.040873843\), and \(K_4=0.108462087\); the crossing is on the \(D-K_4\) branch.

Below \(\varepsilon^*\), the Gram is PSD in the scanned narrow regime; above \(\varepsilon^*\), it is indefinite. The \(D\)-gap stays open at both crossovers: the \(44\) entry overshoots \(h_4\) (\(1.008132859\) at \(\lambda=0.7\); \(0.065123376\) at \(\lambda=1.3\)). Equality \(D=h_4\) occurs only at larger widths, \(\varepsilon=0.04887849934\) and \(\varepsilon=0.1375444633\), where \(\lambda_{\min}\) is already negative (\(-0.261212689\) and \(-0.065582349\), respectively).

The diagonal has asymptotic \(D=2\log(1/\varepsilon)-5.639264159\ldots+O(\varepsilon)\); the crossover roots used the full Weil integral, not only the asymptotic. This finite PSD crossover does not establish all-width contractivity \(\|C_N f\|^2\le B_N(f)\). Labels remain exact: this is a model-internal finite-sector computation, and finite PSD does not prove \(MI(\lambda)\), ARP, or RH.

## PSD + \(D=h_4\) flip window

The computation script `bump_crossover.py` reproduces the crossover and equality-width values above: \(\varepsilon^*=0.031458123084777\) and \(0.12366748451381\), with equality widths \(0.04887849934136\) (\(\lambda_{\min}=-0.261212688622\)) and \(0.13754446331195\) (\(\lambda_{\min}=-0.0655823487319\)), at \(\lambda=0.7\) and \(1.3\), respectively.

PSD together with \(D=h_4\) is not impossible on \(\{1,2,4\}\). Numerically, the flip window is \(\lambda\in(1.1025141996912,\,1.2701771545491)\). At \(\lambda=1.2\), \(\varepsilon_{eq}=0.11399634124374<\varepsilon^*=0.12684863171576\) and \(\lambda_{\min}=+0.118750282633\), with \(h_4=0.1475157723\), \(K_2=-0.02519780523\), and \(K_4=0.01537972706\).

The following reduction is proved by exact algebra: at \(D=h_4\), PSD is equivalent to \(K_4\le h_4\) and \(2K_2^2\le h_4(h_4+K_4)\). Also proved: any sector set containing \(\{1,2,4\}\) as a principal submatrix inherits indefiniteness when the triple fails. Larger sectors nevertheless break again at \(\lambda=1.2\) in the numerical scan; for example, \(\{1,2,4,8\}\) has \(\lambda_{\min}\approx-2.14\).

Open: a rigorous interval-arithmetic proof of the counterexample and an analytic failure proof for \(\lambda<\lambda_a=1.1025141996912\). This finite counterexample does not establish all-width contractivity \(\|C_N f\|^2\le B_N(f)\). Labels remain exact: the flip-window values are finite model-internal computations, and they do not prove \(MI(\lambda)\), ARP, or RH.
