#!/usr/bin/env python3
"""Larger-sector scan at lambda = 1.2 and eps = eps_eq(1.2).

This script extends the {1,2,4} reading-A Gram in bump_crossover.py to
{1,2,4,8} and {1,2,3,4}.  The diagonal is the same literal Gaussian-bump
diagonal D_lambda(eps), imported from bump_crossover.py so that the two
scripts cannot drift apart.  At the filed equality width,
D_lambda(eps_eq) = h_4(lambda) up to the quoted rounding of eps_eq.

Generalized reading-A off-diagonal convention
----------------------------------------------
For distinct sectors i < j, put k = j/i and d = log k.  The entry is
weighted by the ratio weight w_lambda(k) = 2 cos^2(lambda log k), not by
w_lambda(i) or w_lambda(j):

    G_ij = w_lambda(k) * [alpha(eps) * C(k) - 2 Lambda(k)/sqrt(k)],

where

    C(k) = 4 cosh(d/2) - 2 exp(-d/2)/(1 - exp(-2d)),
    alpha(eps) = 2 sqrt(pi) eps.

Here Lambda(k) is the prime-power atom at the ratio k: Lambda(k) = log p
when k = p^r for a prime p and integer r >= 1, and Lambda(k) = 0 otherwise.
In particular, the noninteger ratios 3/2 and 4/3 carry no prime-power atom.
Thus, for example, G_24 carries w_lambda(2), G_28 carries w_lambda(4), and
G_23 carries w_lambda(3/2).

Labels: model-internal finite-sector computation.  This finite scan does
not prove MI(lambda), ARP, or RH.
"""

from fractions import Fraction

import mpmath as mp

import bump_crossover as bc

mp.mp.dps = 30

LAMBDA = mp.mpf("1.2")
EPS_EQ = mp.mpf("0.11399634124374")

SECTOR_SETS = {
    (1, 2, 4, 8): mp.mpf("-2.14"),
    (1, 2, 3, 4): mp.mpf("-0.58"),
}


def prime_power_log(ratio):
    """Return log p if ratio is p^r for a prime p, and 0 otherwise."""
    if ratio.denominator != 1:
        return mp.mpf(0)

    k = ratio.numerator
    if k < 2:
        return mp.mpf(0)

    p = next(d for d in range(2, k + 1) if k % d == 0)
    while k % p == 0:
        k //= p
    return mp.log(p) if k == 1 else mp.mpf(0)


def pair_entry(i, j):
    """Return the generalized reading-A entry and its explicit factors."""
    ratio = Fraction(max(i, j), min(i, j))
    k = mp.mpf(ratio.numerator) / ratio.denominator
    d = mp.log(k)

    coeff = 4 * mp.cosh(d / 2) - 2 * mp.e ** (-d / 2) / (1 - mp.e ** (-2 * d))
    weight = bc.w_lambda(LAMBDA, k)
    lam_k = prime_power_log(ratio)
    bracket = bc.alpha(EPS_EQ) * coeff - 2 * lam_k / mp.sqrt(k)
    value = weight * bracket

    return {
        "ratio": ratio,
        "weight": weight,
        "lambda_k": lam_k,
        "coeff": coeff,
        "bracket": bracket,
        "value": value,
    }


def build_gram(sectors, diagonal):
    gram = mp.matrix(len(sectors), len(sectors))
    pair_data = {}

    for a, i in enumerate(sectors):
        for b, j in enumerate(sectors):
            if a == b:
                gram[a, b] = diagonal
            elif a < b:
                data = pair_entry(i, j)
                pair_data[(i, j)] = data
                gram[a, b] = data["value"]
                gram[b, a] = data["value"]

    return gram, pair_data


def sorted_eigenvalues(gram):
    eigenvalues, _ = mp.eigsy(gram)
    return sorted(eigenvalues[i] for i in range(gram.rows))


def print_matrix(gram):
    for a in range(gram.rows):
        row = "  ".join(mp.nstr(gram[a, b], 12) for b in range(gram.cols))
        print(f"  [{row}]")


def main():
    diagonal = bc.D_lambda(LAMBDA, EPS_EQ)
    h4 = bc.h4(LAMBDA)

    print(f"lambda = {mp.nstr(LAMBDA, 8)}")
    print(f"eps_eq = {mp.nstr(EPS_EQ, 14)}")
    print(f"D_lambda(eps_eq) = {mp.nstr(diagonal, 15)}")
    print(f"h_4(lambda)      = {mp.nstr(h4, 15)}")
    print(f"D - h_4          = {mp.nstr(diagonal - h4, 6)}")
    assert abs(diagonal - h4) < mp.mpf("1e-12")

    for sectors, filed_lambda_min in SECTOR_SETS.items():
        gram, pair_data = build_gram(sectors, diagonal)
        eigenvalues = sorted_eigenvalues(gram)
        lambda_min = eigenvalues[0]

        print()
        print(f"sectors = {sectors}")
        print("off-diagonals (ratio-weighted, generalized reading A):")
        for (i, j), data in pair_data.items():
            ratio = data["ratio"]
            ratio_text = (
                str(ratio.numerator)
                if ratio.denominator == 1
                else f"{ratio.numerator}/{ratio.denominator}"
            )
            print(
                f"  G_{i}{j}: k={ratio_text}, "
                f"w_lambda(k)={mp.nstr(data['weight'], 12)}, "
                f"Lambda(k)={mp.nstr(data['lambda_k'], 12)}, "
                f"C(k)={mp.nstr(data['coeff'], 12)}, "
                f"bracket={mp.nstr(data['bracket'], 12)}, "
                f"G={mp.nstr(data['value'], 12)}"
            )

        print("Gram matrix:")
        print_matrix(gram)
        print(
            "eigenvalues = "
            + ", ".join(mp.nstr(value, 15) for value in eigenvalues)
        )
        print(f"lambda_min = {mp.nstr(lambda_min, 15)}")
        print(f"filed value ~= {mp.nstr(filed_lambda_min, 5)}")

        assert abs(lambda_min - filed_lambda_min) < mp.mpf("0.005")
        print("reproduces the filed two-decimal value")

    print()
    print(
        "Labels: model-internal finite-sector computation; this finite scan "
        "does not prove MI(lambda), ARP, or RH."
    )


if __name__ == "__main__":
    main()
