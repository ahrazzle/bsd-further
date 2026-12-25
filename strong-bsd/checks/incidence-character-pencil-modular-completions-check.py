#!/usr/bin/env python3
"""Finite tests of the local character formulas and affine prime means."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt, lcm


def matrices(m):
    for a, b, c, d in product(range(m), repeat=4):
        if gcd(a*d-b*c, m) == 1:
            yield a, b, c, d


def primitive(m):
    return [(x, y) for x, y in product(range(m), repeat=2) if gcd(x, y, m) == 1]


def fixed(m, rows, F):
    a, b, c, d = F
    return [(x, y) for x, y in rows if (x*a+y*c-x) % m == (x*b+y*d-y) % m == 0]


def mu(d):
    sign = 1
    for p in (3, 5):
        if d % p == 0:
            sign *= -1
            d //= p
            if d % p == 0:
                return 0
    assert d == 1
    return sign


def divisors(m):
    return [d for d in range(1, m+1) if m % d == 0]


def check_group(m):
    rows = primitive(m)
    total = count = 0
    for F in matrices(m):
        count += 1
        total += len(fixed(m, rows, F))
    assert total == count
    for d in divisors(m):
        annihilated = list(product(range(0, m, m//d), repeat=2))
        for x, y in rows:
            values = Counter((x*i+y*j) % m for i, j in annihilated)
            assert len(values) == d and set(values.values()) == {d}
        split = sum(Q(mu(t), t*t)*Q(gcd(d, t), d)**2 for t in divisors(m))
        assert split == (Q(len(rows), m*m) if d == 1 else 0)
    print(f"m={m}: primitive rows {len(rows)}, invertible matrices {count}, mean one")


def check_characters(m):
    # Coefficients of the m-th cyclotomic polynomial, constant term first.
    poly = {3: [1, 1, 1], 5: [1]*5,
            9: [1, 0, 0, 1, 0, 0, 1],
            15: [1, -1, 0, 1, -1, 1, 0, -1, 1]}[m]
    for a, b in product(divisors(m), repeat=2):
        chars = [(u, v) for u, v in product(range(a), range(b))
                 if lcm(a//gcd(u, a), b//gcd(v, b)) == m]
        for x, y in product(range(a), range(b)):
            predicted = sum(mu(m//d)*gcd(a, d)*gcd(b, d)
                            for d in divisors(m)
                            if x % gcd(a, d) == 0 and y % gcd(b, d) == 0)
            # Exact exponential sum by reduction modulo the cyclotomic polynomial.
            coeff = [0]*m
            for u, v in chars:
                coeff[(x*u*(m//a)+y*v*(m//b)) % m] += 1
            coeff[0] -= predicted
            for k in reversed(range(len(coeff)-len(poly)+1)):
                top = coeff[k+len(poly)-1]
                for i, z in enumerate(poly):
                    coeff[k+i] -= top*z
            assert not any(coeff)


def check_lifts(h):
    m = 3
    V = list(product(range(m), repeat=2))
    rows = primitive(m)
    linear = list(matrices(m))
    counts = Counter()
    rational = split = 0
    for F in linear:
        tests = fixed(m, rows, F)
        for columns in product(V, repeat=h):
            eligible = [sum((a*x+b*y) % m == 0 for x, y in columns)
                        for a, b in tests]
            g = eligible.count(h)
            counts[g] += 1
            if F == (1, 0, 0, 1):
                split += g
            rational += sum(all((a*x+b*y) % m == 0 for x, y in columns[:2])
                            for a, b in tests)
    total = sum(counts.values())
    mean = Q(sum(g*k for g, k in counts.items()), total)
    assert mean == Q(1, m**h)
    assert mean*m**(h-2) == Q(rational, total) == Q(1, m*m)
    assert Q(split*m**(h-2), len(V)**h) == Q(8, 9)
    assert Q(counts[8], total) == Q(1, len(linear)*m**(2*h))
    assert 1-Q(counts[0], total) == mean/(m-1)-Q(m, len(linear)*m**(2*h))
    print(f"Level three, Selmer dimension {h}, image mean {mean}, lift mean 1/9")


def add_mod(p, R, S):
    if R is None or S is None:
        return S if R is None else R
    x, y = R
    X, Y = S
    if x == X and (y + Y) % p == 0:
        return None
    a, b = ((3*x*x - 54*x + 170, 2*y) if x == X else (Y-y, X-x))
    slope = a * pow(b, -1, p) % p
    Z = (slope*slope + 27 - x - X) % p
    return Z, (slope*(x-Z) - y) % p


def check_curve():
    hist = Counter()
    for p in range(11, 501, 2):
        if p == 17 or any(p % q == 0 for q in range(2, isqrt(p)+1)):
            continue
        points = [None]+[(x, y) for x, y in product(range(p), repeat=2)
                         if (y*y-x*(x-10)*(x-17)) % p == 0]
        triples = {add_mod(p, P, add_mod(p, P, P)) for P in points}
        image = triples
        for P in ((1, 12 % p), (8, 12 % p)):
            shifts = [None, P, add_mod(p, P, P)]
            image = {add_mod(p, Q0, T) for Q0 in image for T in shifts}
        assert len(points) % len(image) == 0
        hist[len(points)//len(image)-1] += 1
    assert set(hist) <= {0, 2, 8}
    print("Rational primitive annihilator counts through prime 500", dict(hist))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for m in (3, 5, 9, 15):
        check_group(m)
        check_characters(m)
    for h in (2, 4):
        check_lifts(h)
    check_curve()
