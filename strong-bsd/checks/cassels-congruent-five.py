"""Finite checks for cassels-congruent-five.md."""
from fractions import Fraction as F
from math import isqrt, prod
from pathlib import Path
from runpy import run_path

shared = run_path(str(Path(__file__).with_name('cassels-congruent-tower.py')))
bit, ground, span, dot = [shared[n] for n in ('bit', 'ground', 'span', 'dot')]

FIRST = [11, 19, 3, 67]
SECOND = [43, 1867, 307, 1627, 59, 971]
PRIMES = FIRST + SECOND
BASIS = [-1, 2, 5] + PRIMES
L = len(BASIS)
ORD1 = ((1 << len(FIRST))-1) << 3
KERNEL = span([ORD1, ORD1 << L])


def points():
    for n, x, y in [(5, F(25, 4), F(75, 8)),
                    (5*prod(FIRST), F(2658225, 4), F(4111811775, 8))]:
        assert n in (5, 210045)
        assert y*y == x*x*x - n*n*x and y
        print('checked point', n, x, y)


def parameters():
    assert len(set(PRIMES)) == len(PRIMES)
    for p in PRIMES:
        assert p % 8 == 3 and all(p % i for i in range(2, isqrt(p)+1))
    for i in range(0, len(PRIMES), 2):
        p, q = PRIMES[i:i+2]
        for r in [5] + PRIMES[:i]:
            assert bit(p, r) == bit(q, r)
            assert bit(r, p) == bit(r, q)
    assert all(not bit(prod(FIRST), q) for q in SECOND)
    print('block products', prod(FIRST), prod(SECOND))


def detect(allowed, candidates, primes):
    sizes = []
    for p in primes[::2]:
        row = sum(bit(q, p) << j for j, q in enumerate(allowed))
        candidates = {z for z in candidates if not dot(z, row) and not dot(z >> L, row)}
        sizes.append(len(candidates))
    print('rational representatives after each test', sizes)
    return candidates


def restrict(z):
    return min(z ^ k for k in KERNEL)


def check():
    for twist in [[], FIRST, SECOND, PRIMES]:
        space = ground([5]+twist, [], BASIS)
        print('rational parameter', 5*prod(twist), 'two-Selmer order', len(space))
        assert len(space) == 8
    assert detect(BASIS[:3], ground([5], [], BASIS), FIRST) == {0}
    old = ground([5], FIRST, BASIS)
    new = ground([5]+SECOND, FIRST, BASIS)
    assert old & new == KERNEL
    assert detect(BASIS[:3+len(FIRST)], old, SECOND) == KERNEL
    W, V = {restrict(z) for z in old}, {restrict(z) for z in new}
    assert len(W) == len(V) == 64 and W & V == {0}
    print('restricted relaxed groups', len(W), len(V), 'intersection', len(W & V))

    # These counts are consequences of the transfer formula.
    s = list(range(6))
    for i, block in enumerate([FIRST, SECOND], start=1):
        s = [0] + [(1 << i)*len(block) - 4 + 2*x for x in s[:-1]]
        v = [x - (1 << i)*j for j, x in enumerate(s)]
        print('predicted finite quotient log2 counts', v)
        assert v == ([0, 2, 2, 2, 2, 2] if i == 1 else [0, 16, 20, 20, 20, 20])


if __name__ == '__main__':
    points()
    parameters()
    check()
