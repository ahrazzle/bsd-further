#!/usr/bin/env python3
"""Finite rational checks for the divisor of the height ball."""

from fractions import Fraction as Q
from itertools import product
from math import isqrt, lcm, prod


def add(P, R):
    if P is None or R is None:
        return R if P is None else P
    x, y = map(Q, P)
    X, Y = map(Q, R)
    if x == X and y == -Y:
        return None
    slope = ((3*x*x - 54*x + 170)/(2*y) if x == X else (Y-y)/(X-x))
    Z = slope*slope + 27 - x - X
    W = slope*(x-Z) - y
    assert W*W == Z*(Z-10)*(Z-17)
    return Z, W


def multiples(P, bound):
    yield None
    R = None
    for _ in range(bound):
        R = add(R, P)
        yield R
        yield R[0], -R[1]


def box_check():
    B = 1
    count = 0
    for A, C in product(multiples((1, 12), 8), multiples((8, 12), 8)):
        R = add(A, C)
        if R is None:
            continue
        denom = R[0].denominator
        b = isqrt(denom)
        assert denom == b*b
        B = lcm(B, b)
        count += 1
    assert count == 288
    first = next(m for m in range(2, 10000) if B % m)
    assert first > 50
    print("Box", count, "nonzero points, denominator lcm bits",
          B.bit_length(), "first missing integer", first)


def point_count(p):
    return 1 + sum(1 for x in range(p) for y in range(p)
                   if (y*y - x*(x-10)*(x-17)) % p == 0)


def jordan_check():
    primes = (127, 131, 137, 139)
    exponents = (2, 1, 3, 1)
    B = prod(p**e for p, e in zip(primes, exponents))
    divs = [prod(p**j for p, j in zip(primes, js))
            for js in product(*(range(e+1) for e in exponents))]
    squarefree = [d for d in divs if all(d % (p*p) for p in primes)]
    counts = {p: point_count(p) for p in primes}
    gp = {p: Q(p-n, n-1) for p, n in counts.items()}
    coeff = {d: prod(gp[p] for p in primes if d % p == 0) for d in squarefree}
    for z in (1, 2):
        def J(m):
            return m**z * prod(1-Q(1, p**z) for p in primes if m % p == 0)

        law = {d: Q(J(B//d), B**z) for d in divs}
        assert sum(law.values()) == 1
        for n in divs:
            assert sum(w for d, w in law.items() if d % n == 0) == Q(1, n**z)
        for p in primes:
            u = Q(1, p**z)
            n = counts[p]
            M = 1 + (p*u-1) / (n*(1-u))
            for j in range(5):
                target = Q(n-1, n*M) if j == 0 else (p-1)*u**j/(n*M)
                assert target == (1-u)*u**j*(1+gp[p])**(j >= 1)/(1+gp[p]*u)

        def W(d, s):
            return sum(Q(g, n**s) for n, g in coeff.items() if d % n == 0)

        raw = sum(w * W(d, 1) * W(d, 2) for d, w in law.items())
        expanded = sum(Q(a*b, n*m*m*lcm(n, m)**z) for n, a in coeff.items()
                       for m, b in coeff.items())
        euler = Q(1)
        for p, g in gp.items():
            u = Q(1, p**z)
            local = (1+g*u/p)*(1+g*u/(p*p))
            euler *= local*(1+g*g*u*(1-u)/(p**3*local))
        assert raw == expanded == euler
    print("Jordan law and mixed moment checked on", len(divs),
          "divisors for z=1,2 with local counts", counts)


if __name__ == "__main__":
    box_check()
    jordan_check()
