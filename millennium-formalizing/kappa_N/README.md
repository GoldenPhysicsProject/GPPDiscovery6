# kappa_N diagnostic — is Weil positivity gapless?

Filed 2026-12-15 for Turbo audit; not banked.
**Numerical evidence only; no claim about RH.**

Run: `python3 kappa_N.py | tee kappa_N.log` (numpy/scipy/mpmath, ~25 s).

## Definitions

Weil quadratic form via Guinand–Weil explicit formula. For real even `g`,
`Q(g) = W(f)`, `f` = autocorrelation of `g`, `hat f(t) = |hat g(t)|^2`,
`hat g(t) = ∫ g(x) e^{itx} dx`:

```
Q(g) = 2·hat g(i/2)^2                                  [pole]
     + (1/π) ∫_0^∞ |hat g(t)|^2 Ψ(t) dt               [archimedean]
     − 2 Σ_{n≥2} Λ(n)/√n · f(log n)                   [primes]
Ψ(t) = Re ψ(1/4 + it/2) − log π,   f(u) = ∫ g(x)g(x−u) dx
```

Spectrally (if RH) `Q(g) = Σ_γ |hat g(γ)|^2 ≥ 0`. All κ values are computed
from the arithmetic side only. Zeros are used once, to validate two diagonal
entries (agreement 6e-7 and 3e-5, consistent with the truncated zero tail).

### Why pole-kill + window are essential (normalization warning)

With unrestricted L² normalization κ is meaningless numerically: test
functions can concentrate `hat g` below the first zero γ₁ ≈ 14.13, making
`Q(g)/||g||²` astronomically small (wide Gaussian: ~e^{−200}) via
pole/archimedean/prime cancellation far below float64 resolution. This is the
same reason the bench pole-kills (`hat g(i/2) = ∫ g cosh(x/2) = 0`) and works
in a window class. The two-point margin dip ~7.9e-05 at a≈0.9 is a fixed
configuration, not an optimized eigenvalue; optimized κ over a window is
smaller and L-dependent (below).

## Part A — window basis (main diagnostic)

`g_j(x) = cos(a_j x)` on `[−L, L]`, 0 else, `a_j = (j+½)π/L`, `j < N`
(L² Gram = `L·I`). Pole-killed subspace = exact nullspace of the constraint
vector `hat g_j(i/2)`. Prime sum finite (`n ≤ e^{2L}`).
`κ_N(L) = min Q(g)/||g||²` over the pole-killed span.
Archimedean integral Simpson on `[0, 4000]`, h=0.02; resolution/tail check
in log (κ stable to ~3e-4 relative at the stiffest point L=0.6, N=32).

| L | κ_4 | κ_8 | κ_16 | κ_32 (plateau) |
|---|-----|-----|------|-----------------|
| 0.40 | 3.30e-01 | 2.61e-01 | 2.45e-01 | 2.35e-01 |
| 0.50 | 1.92e-02 | 1.65e-02 | 1.42e-02 | 1.31e-02 |
| 0.60 | 4.55e-04 | 8.42e-05 | 8.19e-05 | 7.65e-05 |
| 0.70 | 2.00e-05 | 1.19e-07 | 7.09e-08 | 6.39e-08 |

Reading: at **fixed L, κ_N decreases in N to a positive plateau** (a genuine
gap on that window — prolate-type concentration limit). The **plateau
collapses super-exponentially as L grows**: ×1/18, ×1/172, ×1/1196 per +0.1
in L. So positivity is gapless only in the limit over all windows/test
functions; every fixed window has a gap, and the gap closes fast. Contrast
Yang–Mills, where a uniform gap over the whole space is the theorem sought.
Without pole-kill κ is 3–5 orders smaller still (log, right column) and
hits the float64 floor by L=0.7 — do not quote those digits.

## Part B — packet correlation Gram (cross-check)

`g_j(x) = exp(−x²/(2σ²)) cos(Ω_j x)`, σ=0.25, Ω_j = 20+4j.
`κ_corr(N)` = smallest eigenvalue of correlation Gram
`B(g_i,g_j)/√(B_ii B_jj)`; control `κ_L2 = min Q(g)/||g||²`.

| N | 2 | 4 | 6 | 8 | 12 | 16 | 24 |
|---|---|---|---|---|----|----|----|
| κ_corr | 1.54e-01 | 1.65e-02 | 4.63e-03 | 1.95e-03 | 8.54e-04 | 6.67e-04 | 4.80e-04 |
| κ_L2 | 8.05e-01 | 6.77e-01 | 5.57e-01 | 5.31e-01 | 5.11e-01 | 5.10e-01 | 5.10e-01 |

κ_corr decays steadily in N (near-null combinations relative to individual
packet Weil norms), while κ_L2 plateaus — normalization dependence is real
and must be stated with any κ claim. Prime sum truncated at log n ≤ 14σ.

## Falsifier conditions

- **Gapless expectation falsified** if the Part A plateau κ(L), at converged
  N and checked quadrature, stops decreasing / is bounded below as L grows
  (e.g. κ(0.8), κ(0.9) computed in higher precision staying ≳1e-7), or if
  κ_corr(N) plateaus at a positive value over two doublings of N.
- **Positivity itself falsified in-subspace** if any κ < 0 by more than the
  numerical error floor (~1e-9 absolute here; quadrature checked above).
  None seen: all κ ≥ 0.

## Limitations

- float64 throughout; κ ≲ 1e-10 unreliable (cancellation). L ≥ 0.8 in Part A
  needs mpmath assembly before quoting.
- N=32 not fully converged at L=0.4 (κ still falling ~1% per step); plateau
  values are upper bounds on the true window infimum.
- Basis-specific: cosine window / Gaussian packets. κ is a property of
  (form, subspace, normalization), not of ζ alone.
- No zeros inserted into any κ; validation diagonal only.
