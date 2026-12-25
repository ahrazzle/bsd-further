#!/usr/bin/env python3
"""Check the finite reductions and unit-orbit cancellation by integer arithmetic."""

from itertools import product
from math import isqrt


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


def mul_mod(p, k, A):
    R = None
    while k:
        if k & 1:
            R = add_mod(p, R, A)
        k //= 2
        A = add_mod(p, A, A)
    return R


def point_count(p):
    counts = [0]*p
    for y in range(p):
        counts[y*y % p] += 1
    return 1+sum(counts[x*(x-10)*(x-17) % p] for x in range(p))


def projected_generators(p, ell, modulus):
    assert p not in (2, 5, 7, 17) and p != ell
    assert all(p % n for n in range(2, isqrt(p)+1))
    n = point_count(p)
    while n % ell == 0:
        n //= ell
    # The prime-to-ell multiplier projects onto the ell-primary part
    # followed by a unit. These examples need at most modulus in that part.
    A = mul_mod(p, n, (1, 12 % p))
    B = mul_mod(p, n, (8 % p, 12 % p))
    assert mul_mod(p, modulus, A) is None
    assert mul_mod(p, modulus, B) is None
    return [mul_mod(p, i, A) for i in range(modulus)], [
        mul_mod(p, i, B) for i in range(modulus)]


def relations(p):
    A, B = projected_generators(p, 2, 8)
    # The odd multiplier fixes the rational torsion.
    T = [None, (0, 0), (10 % p, 0), (17 % p, 0)]
    return {(i, j, t) for i, j, t in product(range(8), range(8), range(4))
            if add_mod(p, A[i], B[j]) == T[t]}


def test_images():
    expected = {frozenset((0, a, b, a ^ b)) for a, b in product(range(16), repeat=2)}
    assert len(expected) == 51
    primes = [
        3, 13, 29, 31, 41, 59, 61, 67, 71, 73, 89, 101, 109, 127, 149, 151,
        167, 173, 179, 197, 199, 211, 227, 229, 239, 263, 271, 373, 379, 401,
        409, 419, 557, 619, 683, 743, 809, 827, 1033, 1063, 1093, 1201,
        1223, 1249, 1259, 1279, 1283, 1289, 1307, 1361, 1381, 1453, 1471,
        1481, 1483, 1597, 1733, 1789, 1889, 1913, 2689, 2711, 2719, 2909,
        3217, 4441, 4759, 9613, 15661, 19801]
    data = {p: relations(p) for p in primes}
    single = {frozenset(i % 2 + 2*(j % 2) + 4*t for i, j, t in H)
              for H in data.values()}
    assert single == {H for H in expected if len(H) == 4}
    print("mod-two subgroups from single primes", len(single))
    # Unwanted odd parts are killed by multiplying a solution by an odd
    # integer. This keeps its residue modulo two and its torsion entries.
    observed = {
        frozenset(i % 2 + 2*(j % 2) + 4*t for i, j, t in data[p] & data[q])
        for p, q in product(primes, repeat=2) if p < q}
    assert observed == expected
    print("mod-two subgroups from distinct prime pairs", len(observed))


def test_signs():
    observed = set()
    for p in (3, 37, 61, 127, 173, 191, 293, 587):
        A, B = projected_generators(p, 5, 5)
        observed.add(frozenset((i, j) for i, j in product(range(5), repeat=2)
                               if add_mod(p, A[i], B[j]) is None))
    expected = {frozenset((i*x % 5, i*y % 5) for i in range(5))
                for x, y in product(range(5), repeat=2)}
    expected.add(frozenset(product(range(5), repeat=2)))
    assert len(expected) == 8 and observed == expected
    # The cosine difference has pattern (0,c,-c,-c,c), c=sqrt(5)/2.
    # The table below gives twice the example with epsilon=1/sqrt(5).
    values = [2, 3, 1, 1, 3]
    for H in observed:
        assert sum(values[u] for u, v in H) == len(H)*values[0]
    assert sum(values) != len(values)*values[1]
    print("mod-five subgroups from single primes", len(observed))
    print("positive example cancels on every subgroup, translate differs")


if __name__ == '__main__':
    for ell, p, trace in [(3, 11, -4), (5, 3, 0), (7, 19, 4)]:
        assert p+1-point_count(p) == trace
        assert pow(trace*trace-4*p, (ell-1)//2, ell) == ell-1
    test_images()
    test_signs()
