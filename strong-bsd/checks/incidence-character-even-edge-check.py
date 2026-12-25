#!/usr/bin/env python3
"""Finite identities in incidence-character-even-edge.md."""
from fractions import Fraction as Q
from itertools import product
from math import comb, isqrt


def corners():
    vertices = list(product((0, 1), repeat=4))
    weights = [(i, v) for v in vertices for i in range(4) if not v[i]]
    assert len(weights) == 32
    for j, b in product(range(4), (0, 1)):
        assert sum(v[j] == b for v in vertices) == 8
        assert sum(i != j and v[j] == b for i, v in weights) == 12


def prime(p):
    def sign(v):
        x = pow(v, (p-1)//2, p)
        return -1 if x == p-1 else x

    a = -sum(sign(x*(x-10)*(x-17)) for x in range(p))
    m = Q(-a, p-3)
    assert Q(1, p)+Q(4, p-3) < 1
    for x in (Q(-1), Q(-1, 3), Q(0), Q(2, 3), Q(1)):
        ell = {d: 1/(1+x*x/p-d*a*x/p) for d in (1, -1)}
        mean = sum((1+d*m)/2*ell[d] for d in ell)
        r = a*x/(p+x*x+m*a*x)
        for d in ell:
            assert ell[d] == mean*(1+r*(d-m))


def atoms(v, m):
    # Pairing of delta'_v - delta'_(8-v) with (4-u)^m.
    pairing = m*((4-v)**(m-1) - (v-4)**(m-1))
    assert pairing/(2*m*4**(m-1)) == ((4-v)/4)**(m-1)
    if m == 2:
        one_sided = 2*(4-v)
        assert one_sided/8 == pairing/16


def bernstein(n, m):
    weights = [min(Q(1), max(Q(0), Q(j-n, n))) for j in range(m+1)]
    c = [Q(0)]*(m+1)
    for j, b in enumerate(weights):
        for k in range(m-j+1):
            c[j+k] += b*comb(m, j)*comb(m-j, k)*(-1)**k
    assert not any(c[:n+1]) and sum(map(abs, c)) <= 3**m
    for x in (Q(0), Q(1, 11), Q(2, 5), Q(1)):
        b = weights[:]
        for l in range(4):
            direct = sum(comb(j, l)*c[j]*x**(j-l) for j in range(l, m+1))
            via_diff = comb(m, l)*sum(v*comb(m-l, j)*x**j*(1-x)**(m-l-j)
                                         for j, v in enumerate(b))
            assert direct == via_diff
            b = [v-u for u, v in zip(b, b[1:])]


if __name__ == "__main__":
    corners()
    primes = [p for p in range(11, 300) if p != 17 and
              all(p % j for j in range(2, isqrt(p)+1))]
    for p in primes:
        prime(p)
    for v, m in product((Q(0), Q(1, 8), Q(1), Q(2), Q(7, 2)), range(2, 52, 2)):
        atoms(v, m)
    for n in range(1, 5):
        bernstein(n, 16*n)
    print("8 coordinate periods,", len(primes), "prime factors, 125 atom tests")
    print("64 exact binomial derivative tests passed")
