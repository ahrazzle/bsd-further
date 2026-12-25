#!/usr/bin/env python3
"""Finite checks for the tilted Riesz weights and six-scale interpolation."""

from collections import Counter
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod


def scales(n, h):
    law = Counter(prod(Q(n*n+j, n*n) for j in indices)
                  for indices in product(range(1, n*n+1), repeat=n))
    count = n**(2*n)
    normalization = Q(3*n*n+1, 2*n*n)**n
    assert sum(u*freq for u, freq in law.items()) == normalization*count

    def coef(d):
        return Q(d, d+1) if d % 3 else Q(0)

    def divisor_count(m):
        return sum(m % i == 0 for i in range(1, m+1))

    direct = tilted = Q(0)
    for u, freq in law.items():
        prob = Q(freq, count)
        for d in range(1, int(h*u)+1):
            for m in range(1, int(h*u/d)+1):
                direct += (prob*coef(d)*Q(divisor_count(m), m*h)
                           * (1-d*m/(h*u))**n)
        for m in range(1, int(h*u)+1):
            y = h*u/m
            W = (n+1)/y*sum(coef(d)*(1-d/y)**n for d in range(1, int(y)+1))
            tilted += (prob*u/normalization)*Q(divisor_count(m), m*m)*W
    assert (n+1)*direct/normalization == tilted
    return direct, tilted


# Taylor coefficients at s=1 through degree 6.
getcontext().prec = 78
ORDER = 6
ONE = [D(1)]+[D(0)]*ORDER


def mul(a, b):
    return [sum(a[k]*b[i-k] for k in range(i+1)) for i in range(ORDER+1)]


def divide(a, b):
    q = []
    for i in range(ORDER+1):
        q.append((a[i]-sum(q[k]*b[i-k] for k in range(i)))/b[0])
    return q


def exp_poly(c):
    return [c**k/factorial(k) for k in range(ORDER+1)]


def phi(n):
    coeffs = [D(0)]*(ORDER+1)
    for j in range(1, n*n+1):
        u = 1+D(j)/(n*n)
        for i, val in enumerate(exp_poly(u.ln())):
            coeffs[i] += u*val
    J = [v/coeffs[0] for v in coeffs]
    P = ONE
    for _ in range(n):
        P = mul(P, J)
    for k in range(1, n+2):
        P = divide(P, [D(1), 1/D(k)]+[D(0)]*(ORDER-1))
    assert P[0] == 1
    return P


def solve(M):
    for i in range(ORDER):
        pivot = max(range(i, ORDER), key=lambda k: abs(M[k][i]))
        M[pivot], M[i] = M[i], M[pivot]
        M[i] = [v/M[i][i] for v in M[i]]
        for k in range(ORDER):
            if k != i:
                M[k] = [u-M[k][i]*v for u, v in zip(M[k], M[i])]
    return [row[-1] for row in M]


def jets(n):
    P = [phi(n+j) for j in range(ORDER)]
    R = [divide(Qj, P[0]) for Qj in P]
    dyadic = exp_poly(D(2).ln())
    dyadic[0] = D(0)
    cols = [mul(dyadic, r) for r in R]
    M = [[v[k] for v in cols]+[R[1][k]] for k in range(1, ORDER+1)]
    c = solve(M)
    error = max(abs(R[1][k]-ONE[k]-sum(v[k]*z for v, z in zip(cols, c)))
                for k in range(ORDER+1))
    assert error < D('1e-58')
    assert sum(c) > 0
    print(f"n={n}, coefficient sum {sum(c):.9f}, Taylor residual {error:.2E}")
    return sum(c)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for n in (1, 2, 3):
        a, b = scales(n, 1)
        u, v = scales(n, 2)
        assert (n+1)*(u-a) == (v-b)*Q(3*n*n+1, 2*n*n)**n
    print("Exact tilted and direct sums agree at b=2, h=1,2 and n=1,2,3")
    limit = D(4)/3-1/(2*D(2).ln())
    distances = [abs(jets(n)-limit) for n in (4, 12, 28)]
    assert distances[0] > distances[1] > distances[2]
    print(f"Limiting coefficient sum {limit:.9f}")
