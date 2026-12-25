#!/usr/bin/env python3
"""Arithmetic checks of the divisor collapse and changed local factors."""
from fractions import Fraction as Fr
from functools import cache
from itertools import product
from math import gcd


def cubic(v):
    x, y, z = v
    return x*(x-10*z)*(x-17*z)-y*y*z


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def divs(n):
    return [d for d in range(1, n+1) if n % d == 0]


def mu(n):
    if n == 1:
        return 1
    p = divs(n)[1]
    return 0 if n % (p*p) == 0 else -mu(n//p)


@cache
def ram(q, z):
    return sum(d*mu(q//d) for d in divs(gcd(q, z)))


@cache
def data(q):
    return [(X, ram(q, cubic(X) % q), cubic(X) % q == 0)
            for X in product(range(q), repeat=3)]


@cache
def U(q, n):
    phi = ram(q, 0)
    return Fr(sum(weight*ram(q, dot(n, X) % q)
                  for X, weight, _ in data(q)), q**3*phi)


def collapse(d, n):
    # For e(n.X/d) average over unit multiples of X, yielding c_d(n.X)/phi(d).
    phi = ram(d, 0)
    lhs = Fr(sum(ram(d, dot(n, X) % d) for X, _, ok in data(d) if ok), d*d*phi)
    rhs = sum(U(d//j, tuple(a//j for a in n)) for j in divs(gcd(d, *n)))
    assert lhs == rhs, (d, n, lhs, rhs)


def local(p, a):
    # K'_{p,h} from the parity formula, compared to the three coefficients
    # of the polynomial P'_p multiplied by the geometric factors.
    K = 1+Fr(2, p-1)+Fr(a, p*(p-1))
    v = Fr(p+1-a, p)
    coeff = []
    for h in range(24):
        value = int(h % 2 == 0)*K+((h+1)//2)*v
        coeff.append(Fr(1, p)+Fr(p-1, p)*value)
    poly = [1+Fr(2, p)+Fr(a, p*p), -Fr(1+a, p)-Fr(1, p*p), -Fr(1, p)]
    assert sum(poly) == Fr(p-1, p)*v
    for h in range(24):
        term = sum(c*((h-i)//2+1) for i, c in enumerate(poly) if i <= h)
        assert term == coeff[h]


def run():
    ntests = 0
    for d in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 20, 24, 25, 27):
        assert all(sum(ram(q, z % q) for q in divs(d)) == d*int(z == 0)
                   for z in range(d))
        vectors = [(0, 0, 0), (1, 0, -1), (0, 0, 1), (0, 1, 0), (119, -24, 169)]
        vectors += [(j, 2*j, -3*j) for j in divs(d)]
        for n in vectors:
            collapse(d, n)
            ntests += 1
    nlocal = 0
    for p in (3, 11, 13, 19, 23, 29, 31, 37):
        for a in range(-p, p+1):
            if a*a <= 4*p:
                local(p, a)
                nlocal += 24
    print(ntests, "divisor Fourier identities and", nlocal,
          "local coefficient tests passed")


if __name__ == "__main__":
    run()
