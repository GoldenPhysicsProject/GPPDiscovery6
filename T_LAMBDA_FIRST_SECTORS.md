# T_lambda operator — first-sector check (2026-11-28)

Status: local computation, filed for Turbo audit; not banked. ARP/RH open.

## Question
With sectors `S_N`, `a_lambda(n)=|sigma_{2i lambda}(n)|^2`, does an operator `T_lambda` exist with `W(g*2cos^2(lambda*))=||T_lambda f||^2` for `g=f*f~`?

## Normalisation check
W's sector weight at `n` is `2cos^2(lambda log n)`. The Hecke/coefficient weight `2*a_lambda(n)/d(n)^2` agrees at `n=1,2,3` and every prime, but first diverges at `n=4`.

## First failure coefficient: n=4
With `theta=2 lambda log 2`:
- W/modulation weight: `2cos^2(lambda log 4)=1+cos 2theta`
- Hecke/coefficient weight: `(2/9)a_lambda(4)=(2/9)(3+4cos theta+2cos 2theta)`
- Difference: `(-3+8cos theta-5cos 2theta)/9 = (2/3)theta^2 - (1/3)theta^4 + O(theta^6)`; at `lambda=0.7`, W `0.638370` vs Hecke `1.008133`.

## Labels
- Computed exactly: `a_lambda(2)=2+2cos theta`, `a_lambda(4)=3+4cos theta+2cos 2theta`, and the n=4 divergence.
- The diagonal `diag(sqrt(a_lambda(n)))` exists on coefficient sectors but does not arise from W's modulation side and does not prove the W identity.
- The shift-average operator matches W's modulation weight by construction but is not the Hecke/sigma operator at n=4.
- Open: whether a genuine Hecke-plus-archimedean `T_lambda` exists globally. The n=4 mismatch kills naive sectorwise assembly; it does not by itself prove no operator exists, because archimedean/pole terms and sector mixing are not excluded by a coefficient-only test.
