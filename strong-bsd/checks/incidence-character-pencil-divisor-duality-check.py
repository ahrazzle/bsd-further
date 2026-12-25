#!/usr/bin/env python3
"""Finite checks of the torsor mass identities and the two dyadic signs."""

from fractions import Fraction as Q
from itertools import product


def cubic(x, z):
    return x*(x-10*z)*(x-17*z)


def projective_count(p, j):
    # Good reduction. The disjoint charts are Z=1 and Y=1, X,Z in pR.
    m = p**j
    squares = [0] * m
    for y in range(m):
        squares[y*y % m] += 1
    affine = sum(squares[cubic(x, 1) % m] for x in range(m))
    infinity = sum((z-cubic(x, z)) % m == 0 for x in range(0, m, p)
                   for z in range(0, m, p))
    assert infinity == p**(j-1)
    return affine + infinity


def local_products():
    local = {}
    for p in (3, 11, 13, 19):
        local[p] = projective_count(p, 1)
        for j in (2, 3):
            assert projective_count(p, j) == local[p]*p**(j-1)
    for p in (2, 5, 7, 17):
        smooth = 1 + sum((y*y - cubic(x, 1)) % p == 0
                         and (2*y % p != 0 or (3*x*x-54*x+170) % p != 0)
                         for x in range(p) for y in range(p))
        assert smooth == (p if p == 2 else p+1)
        # Component order two at each bad prime is input from the curve note.
        local[p] = 2*smooth
    primes = list(local)
    beta = {p: Q(p, n)-1 for p, n in local.items()}
    checks = 0
    for a, p in enumerate(primes):
        for q in primes[a+1:]:
            for j, k in product(range(1, 4), repeat=2):
                d = p**j*q**k
                N = local[p]*p**(j-1)*local[q]*q**(k-1)
                assert Q(d, N) == 1+beta[p]+beta[q]+beta[p]*beta[q]
                checks += 1
    print("Depth-one indices", dict(sorted(local.items())))
    print("Composite coefficient checks", checks)


def duality():
    # A cyclic local quotient A, Kummer generator g, extra Selmer generator h.
    cases = 0
    for N in (4, 6, 8):
        for g, h in product(range(N), repeat=2):
            point = {(i*g) % N for i in range(N)}
            image = {(i*g+j*h) % N for i in range(N) for j in range(N)}
            annihilator = {x for x in range(N) if all((x*y) % N == 0 for y in image)}
            x_m = N
            W = x_m*len(annihilator)
            I, J = len(point), len(image)
            assert W*J == x_m*N
            assert Q(1, I*W) == Q(J, I*N*x_m)
            if I == J:
                assert Q(1, I*W) == Q(1, x_m*N)
            cases += 1

    # Check the level dichotomy on cyclic primary factors.
    for p, e, k in product((2, 3, 5), range(1, 5), range(1, 10)):
        F = p**e
        M = F**(1+k)
        for a in range(e*(1+k)+1):
            order = p**a
            assert (M//F) % order == 0 or order >= 2**k
    print("Dual annihilator and index checks", cases, "plus level dichotomy")


def dyadic():
    # On the constant sequence the exponential test with ratio r at scale 2
    # has ratio r^2 at scale 1. The discrepancy tends to positive 1/4.
    for n in (2, 10, 1000, 10**6):
        r = 1-Q(1, n)
        delta = r/(2*(1-r)) - r*r/(1-r*r)
        assert delta == r/(2*(1+r)) == Q(1, 4) - Q(1, 4*(2*n-1))
    print("Dyadic sign model", delta, "limit +1/4")


if __name__ == "__main__":
    local_products()
    duality()
    dyadic()
