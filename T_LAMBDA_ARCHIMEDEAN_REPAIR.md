# T_lambda archimedean/pole repair — verdict (2026-11-29)

Status: local exact computation, filed for Turbo audit; not banked. ARP/RH open.

## Verdict
Archimedean/pole repair **excluded within the natural forms**; `T_lambda` existence remains open via sector mixing.

## Gap
With `theta=2 lambda log 2`, `D=Hecke-W` at `n=4`:
`D(theta)=(-3+8cos theta-5cos 2theta)/9 = (8/3)sin^2(lambda log 2)-(40/9)sin^4(lambda log 2)`.
At `lambda=0.7`, `D=0.369763001546`; at `lambda=1.3`, `D=-0.0400584980431`. D changes sign. Agreement sectors `1,2,3,5,7,11` require any repair `A_lambda(n)=0`.

## Why natural pole forms fail
1. Finite pole-residue weights `A(n)=c_- n^{-1/2}+c_0+c_+ n^{1/2}`: vanishing at `n=1,2,3` forces all coefficients zero (Vandermonde determinant `~0.0393455 != 0`), hence `A(4)=0`, contradicting `D!=0`. Log powers are not simple-pole residues.
2. BoundaryFinitePart pole kernel is a lambda-independent translation kernel; its two-point finite part is `-A*tanh^2(a/2) <= 0`, sign-definite, wrong shape for sign-changing D.
3. Archimedean digamma term under modulation shifts the spectral variable inside a global integral; it does not produce a diagonal sector weight, and carries no prime-2 frequency. The `sin^2(lambda log 2)` frequency in D is 2-local Hecke structure (intermediate divisor 2 in 4).

The only exact diagonal repair is the tautological Hecke-local difference itself, nonzero beyond n=4 (e.g. n=6); labelling it archimedean would be a mislabel.

## Sector mixing
Live alternative, not excluded. Missing piece: construct the off-diagonal operator (divisor-chain couplings such as 1-2-4 plus the archimedean kernel) and prove the global identity, or prove positivity/self-adjointness constraints prevent off-diagonal cancellation of the diagonal mismatch.
