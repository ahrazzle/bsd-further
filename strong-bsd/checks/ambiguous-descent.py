#!/usr/bin/env python3
"""Finite examples for the two sums in section 4 of the descent note."""

from fractions import Fraction
from itertools import product

M = 25
MU = {1: 1, 5: -1, 25: 0}


def test(e1, e2):
    """Check each indicator in one coordinate, including the zero subgroup."""
    group = list(product(range(e1), range(e2)))
    generators = {}
    for a, b in group:
        row = frozenset((i * a % e1, i * b % e2) for i in range(M))
        generators.setdefault(row, (a, b))

    def pairing(functional, point):
        return (functional[0] * point[0] * (M // e1)
                + functional[1] * point[1] * (M // e2)) % M

    for source, x in generators.items():
        # One basis table in (10), evaluated on every functional.
        vanishing = [f for f in group if pairing(f, x) == 0]
        transformed = {}
        for row, u in generators.items():
            coeff = [0] * M
            for f in vanishing:
                coeff[-pairing(f, u) % M] += 1

            # Reduce the sum of powers of a primitive 25th root exactly.
            # Its minimal polynomial is 1 + t^5 + t^10 + t^15 + t^20.
            reduced = [coeff[i] - coeff[20 + i % 5] for i in range(20)]
            assert reduced[1:] == [0] * 19
            value = Fraction(reduced[0], len(group))
            assert value == (Fraction(1, len(source)) if row <= source else 0)
            transformed[row] = value

        for target in generators:
            # The one-coordinate sum in (11).
            recovered = len(target) * sum(
                MU[len(row) // len(target)] * value
                for row, value in transformed.items() if row >= target
            )
            assert recovered == int(target == source)
    print(e1, e2, len(generators), 'subgroups and basis tables verified')
    return len(generators)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    counts = [test(25, 5), test(5, 5), test(25, 25)]
    assert counts == [12, 7, 37]


if __name__ == '__main__':
    main()
