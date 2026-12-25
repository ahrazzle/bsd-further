#!/usr/bin/env python3
"""Local rational primitivity and a dual row field in degree eight."""

from fractions import Fraction as Fr
from functools import cache
from math import isqrt


def add(P, Q):
    if P is None or Q is None:
        return P if Q is None else Q
    x, y = P
    z, w = Q
    if x == z and y+w == 0:
        return None
    slope = ((3*x*x-73)/(2*y) if x == z else (y-w)/(x-z))
    u = slope*slope-x-z
    return u, slope*(x-u)-y


def multiply(n, P):
    Q = None
    while n:
        if n & 1:
            Q = add(P, Q)
        P = add(P, P)
        n //= 2
    return Q


def quotient_size(p):
    if p in (5, 7, 17):
        return 2*(p+1)
    counts = [0]*p
    for y in range(p):
        counts[y*y % p] += 1
    return 1+sum(counts[(x**3-73*x+72) % p] for x in range(p))


def primitive_by_division(p, n, x):
    # These coordinates are on Y^2=X^3-73X+72 with Y=12.
    a, b, mod = -73, 72, p*p
    inv_2y = pow(24, -1, mod)
    start = [0, 1, 24, 3*x**4+6*a*x*x+12*b*x-a*a,
             48*(x**6+5*a*x**4+20*b*x**3-5*a*a*x*x-4*a*b*x-8*b*b-a**3)]

    @cache
    def psi(k):
        if k <= 4:
            return start[k] % mod
        j = k//2
        if k % 2:
            return (psi(j+2)*psi(j)**3-psi(j-1)*psi(j+1)**3) % mod
        return (psi(j)*inv_2y*(psi(j+2)*psi(j-1)**2
                                -psi(j-2)*psi(j+1)**2)) % mod

    assert psi(n) % p == 0
    numerator = x*psi(n)**2-psi(n-1)*psi(n+1)
    assert numerator % p != 0
    return psi(n) != 0


def primitive_direct(p, n, x):
    X, Y = multiply(n, (Fr(x), Fr(12)))
    z = -X/Y
    assert z.numerator % p == 0 and z.denominator % p != 0
    return z.numerator % (p*p) != 0


def local_check(limit=5000):
    counts = [0, 0, 0, 0]
    skipped = [[], []]
    for p in range(3, limit+1, 2):
        if any(p % f == 0 for f in range(2, isqrt(p)+1)):
            continue
        n = quotient_size(p)
        assert n % p and n % 4 == 0
        bits = []
        for i, x in enumerate((-8, -1)):
            if p == 3:
                ok = primitive_direct(p, n, x)
            else:
                ok = primitive_by_division(p, n, x)
                if p <= 31:
                    assert ok == primitive_direct(p, n, x)
            if not ok:
                skipped[i].append(p)
            bits.append(ok)
        counts[bits[0]+2*bits[1]] += 1
    if limit == 5000:
        assert counts == [0, 2, 2, 664]
        assert skipped == [[13, 41], [7, 223]]
    print("Local primitivity masks 0,1,2,3 through", limit, counts)
    print("Primes lacking individual primitivity", skipped)


def octic_field():
    # X=t^2-30, Y=t^7/420-t^5/35-5t^3/2 in Q[t]/(h).
    X = [Fr(-30), Fr(0), Fr(1)]+[Fr(0)]*5
    Y = [Fr(0)]*8
    Y[3], Y[5], Y[7] = Fr(-5, 2), Fr(-1, 35), Fr(1, 420)

    def mul(a, b):
        v = [Fr(0)]*15
        for i, s in enumerate(a):
            for j, t in enumerate(b):
                v[i+j] += s*t
        for k in range(14, 7, -1):
            v[k-2] += 12*v[k]
            v[k-4] += 1260*v[k]
            v[k-8] += 132300*v[k]
        return v[:8]

    yy, xx = mul(Y, Y), mul(X, X)
    xxx, xxxx = mul(xx, X), mul(xx, xx)
    for i in range(8):
        assert yy[i] == xxx[i]+81*xx[i]+1530*X[i]
        assert 3*xxxx[i]+324*xxx[i]+9180*xx[i] == (1530**2 if i == 0 else 0)
    print("Dual octic point satisfies the twist and three-division equations")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    octic_field()
    local_check()
