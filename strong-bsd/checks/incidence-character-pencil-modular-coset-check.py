#!/usr/bin/env python3
"""Exact Kummer coset and denominator identities."""

from fractions import Fraction as Q
from collections import defaultdict
from functools import cache
from itertools import product
from math import isqrt, prod

P, Q0 = (1, 12), (8, 12)
TORSION = (None, (0, 0), (10, 0), (17, 0))
S = (10, 0)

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


def mul(a, R):
    if a < 0:
        return mul(-a, (R[0], -R[1])) if R is not None else None
    S = None
    for _ in range(a):
        S = add(S, R)
    return S


@cache
def data(R):
    if R is None:
        return 1, 0, 1, 1
    a, c = R[0].numerator, R[0].denominator
    b = isqrt(c)
    assert b*b == c
    bad = prod(p for p, x in ((2, 0), (5, 0), (7, 10), (17, 0))
               if (a-x*c) % p == 0)
    h, remainder = divmod((a-10*c)**2 + 70*c*c, bad)
    assert h > 0 and not remainder
    return a, b, bad, h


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


def subgroup(p, generators):
    result, todo = {None}, [None]
    while todo:
        R = todo.pop()
        for A in generators:
            P0 = add_mod(p, R, A)
            if P0 not in result:
                result.add(P0)
                todo.append(P0)
    return result


def reduction(R, p):
    if R is None or R[0].denominator % p == 0:
        return None
    return tuple(x.numerator * pow(x.denominator, -1, p) % p for x in R)


def box():
    points = [add(add(mul(i, P), mul(j, Q0)), T)
              for i, j, T in product(range(-2, 3), range(-2, 3), TORSION)]
    assert len(set(points)) == 100
    for R in points:
        a, b, d, h = data(R)
        R2 = add(R, R)
        assert h == data(add(R2, S))[1]
        for r, D in ((0, 170), (10, -70), (17, 119)):
            numerator = abs((a-r*b*b)**2-D*b**4)
            assert numerator == d*data(add(R2, (r, 0)))[1]
        if R is not None:
            y = R[1]*b**3
            assert y.denominator == 1
            assert 2*b*abs(y) == d*data(R2)[1]
        if R not in TORSION:
            assert data(R2)[1] == 2*prod(data(add(R, T))[1] for T in TORSION)
    print("Duplication checks on", len(points), "points including all torsion")
    return points


def class_check(points):
    for primes in ((), (3,), (11,), (3, 11), (13, 19)):
        left, right, seen = defaultdict(int), defaultdict(int), set()
        for R in points:
            index = tuple(reduction(R, p) for p in primes)
            left[index] += data(R)[3]
            # A class mod 2K_d on S+2E is a class mod K_d + E[2] on lifts.
            if add(R, R) not in seen:
                seen.add(add(R, R))
                orbit = frozenset(tuple(reduction(add(R, T), p) for p in primes)
                                  for T in TORSION)
                right[orbit] += data(add(add(R, R), S))[1]
        e = 1 if primes else 4
        assert sum(x*x for x in left.values()) == 4*e*sum(x*x for x in right.values())
        print("Primes", primes, "classes before and after", len(left), len(right))


def examples():
    found = set()
    for p in range(3, 1000, 2):
        if any(p % j == 0 for j in range(2, isqrt(p)+1)) or p in (5, 7, 17):
            continue
        if not all(pow(v, (p-1)//2, p) == 1 for v in (10, -7)):
            continue
        def double(R):
            return add_mod(p, R, R)
        target = reduction(S, p)
        hit = target in subgroup(p, [double(reduction(R, p)) for R in (P, Q0)])
        if hit not in found:
            print("Split prime", p, "rationally visible", hit)
            found.add(hit)
        if len(found) == 2:
            break
    assert found == {True, False}
    assert data(Q0)[3] == 37
    p = 191
    full = 1 + sum((y*y-x*(x-10)*(x-17)) % p == 0
                   for x in range(p) for y in range(p))
    G = subgroup(p, [reduction(R, p) for R in (P, Q0, *TORSION)])
    assert (full, len(G), len({add_mod(p, R, R) for R in G})) == (200, 100, 25)


if __name__ == "__main__":
    class_check(box())
    examples()
