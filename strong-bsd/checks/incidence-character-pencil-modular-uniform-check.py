#!/usr/bin/env python3
"""Finite tests of the affine stabilizers and primitive-character inversion."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod


def mu(n):
    sign = 1
    for p in (3, 5):
        if n % p == 0:
            n //= p
            sign *= -1
            if n % p == 0:
                return 0
    assert n == 1
    return sign


def stabilizers(m):
    V = list(product(range(m), repeat=2))
    units = {x for x in range(m) if gcd(x, m) == 1}
    dets = {v: set() for v in V}
    for a, b, c, d in product(range(m), repeat=4):
        det = (a*d-b*c) % m
        if det not in units:
            continue
        for x, y in V:
            if ((a-1)*x+b*y) % m == (c*x+(d-1)*y) % m == 0:
                dets[x, y].add(det)
    # The linear stabilizer is already a subgroup of the stabilizer
    # for every possible normal translation subgroup after conjugation.
    assert all(s == units for s in dets.values())
    print(f"m={m}: all {len(V)} point stabilizers have all {len(units)} determinants")


def primitive_inversion(m):
    poly = {3: [1, 1, 1], 5: [1]*5,
            9: [1, 0, 0, 1, 0, 0, 1],
            15: [1, -1, 0, 1, -1, 1, 0, -1, 1]}[m]
    divs = [d for d in range(1, m+1) if m % d == 0]
    matrices = [(1, 0, 0, 1), (1, 1, 0, 1), (1, 0, 0, 2),
                (1, 3, 0, 1), (2, 1, 1, 1), (2, 0, 0, 2)]
    for a, b, c, d in matrices:
        assert gcd(a*d-b*c, m) == 1
        sizes = {}
        for k in divs:
            # A vector has (F-I)v=-z exactly when Fv+z=v.
            sizes[k] = Counter((((1-a)*x-b*y) % k, (-c*x+(1-d)*y) % k)
                               for x, y in product(range(k), repeat=2))
        fixed = [(r, s) for r, s in product(range(m), repeat=2)
                 if gcd(r, s, m) == 1 and
                 (r*(a-1)+s*c) % m == (r*b+s*(d-1)) % m == 0]
        for i, j in product(range(m), repeat=2):
            value = sum(mu(m//k)*sizes[k][i % k, j % k] for k in divs)
            coeff = [0]*m
            for r, s in fixed:
                coeff[(r*i+s*j) % m] += 1
            coeff[0] -= value
            for pos in range(m-len(poly), -1, -1):
                lead = coeff[pos+len(poly)-1]
                for l, z in enumerate(poly):
                    coeff[pos+l] -= lead*z
            assert not any(coeff)
    print(f"m={m}: six linear actions and every affine offset match (3)")


def clipped_product():
    targets = [Q(1), Q(1, 9), Q(1, 25), Q(1)]
    eps = Q(1, 20)
    for shifts in product((-eps, Q(0), eps), repeat=len(targets)):
        observed = [min(Q(1), max(Q(0), t+s)) for t, s in zip(targets, shifts)]
        assert abs(prod(observed)-prod(targets)) <= sum(map(abs, shifts))
    print("Clipped product error bound agrees in 81 rational tests")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for m in (3, 5, 9, 15):
        stabilizers(m)
        primitive_inversion(m)
    clipped_product()
