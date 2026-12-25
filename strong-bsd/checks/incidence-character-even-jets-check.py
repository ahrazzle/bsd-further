#!/usr/bin/env python3
"""Exact coefficient checks for incidence-character-even-jets.md."""
from fractions import Fraction as Q
from math import comb, factorial
from itertools import product


def times(a, b):
    c = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def log_derivatives(mu):
    """Log derivatives from the derivatives mu_j of a function with mu_0=1."""
    assert mu[0] == 1
    out = [Q(0)]
    for j in range(1, len(mu)):
        out.append(mu[j] - sum(comb(j-1, t-1)*out[t]*mu[j-t]
                               for t in range(1, j)))
    return out


def paired_check(rank, roots, n):
    m, scale = 2*n, Q(17, 3)
    s = m/scale
    # Xi(z) = z^rank times the paired product.
    poly = [Q(0)] * rank + [Q(1)]
    law = poly[:]
    for g in roots:
        poly = times(poly, [1, 0, 1/(g*g)])
        p = s*s/(g*g+s*s)
        law = times(law, [1-p, 0, p])
    mass = sum(a*s**j for j, a in enumerate(poly))
    assert sum(law) == 1
    assert all(a*s**j == mass*law[j] for j, a in enumerate(poly))
    # Cancel exp(m) on the two sides of (10).
    jet = poly[m]*factorial(m-1)/(2*scale**(m-1))
    assert jet*s/mass == factorial(m)*law[m]/(2*m**m)

    mu = [sum(p*j**l for j, p in enumerate(law)) for l in range(6)]
    kum = log_derivatives(mu)
    fac = [sum(p*factorial(l)*comb(j, l) for j, p in enumerate(law))
           for l in range(6)]
    a = log_derivatives(fac)
    a[1] -= m
    stirling = [1] + [0]*5
    for l in range(1, 6):
        stirling = [0] + [stirling[i-1]+i*stirling[i] for i in range(1, 6)]
        assert kum[l] == m + sum(stirling[i]*a[i] for i in range(1, l+1))
    k1, k2 = a[1], a[1]+a[2]
    corr = (-k2/2 + Q(3, 24)
            - (k1*k1 - 2*k1*Q(3, 6) + Q(15, 36))/2)
    assert corr + Q(1, 12) == -(a[2]+a[1]**2)/2


def mean_check(k):
    mean = (3-k)/2
    second = mean*mean + Q(1, 4)
    a2 = -Q(3, 2) + k/4
    for r in (k, k/2, k/3):
        d2 = r*r*mean*mean - r*mean - r*(k-r)/4
        assert d2 == r*a2 + r*r*second
    assert -k*(second+a2)/2 == -k*(k-1)*(k-4)/8


def perturb(c, sign):
    # Coefficients in the scaled variable x=4Tz, after removing 2Cz.
    u, v = (1+sign*c)/2, (1-sign*c)/2
    sinh = [u**l/factorial(l) if l%2 else 0 for l in range(26)]
    cosh = [v**l/factorial(l) if l%2 == 0 else 0 for l in range(26)]
    prod = times(sinh, cosh)
    for l in range(1, 26, 2):
        assert 2*prod[l]*factorial(l) == 1+sign*c**l
    for N in range(2, 13):
        assert (c / c**(2*N-1)) == c**(2-2*N)


if __name__ == "__main__":
    roots = [Q(1, 3), Q(2, 5), Q(1), Q(7, 6), Q(4), Q(13, 3)]
    count = 0
    for rank, r, n in product((0, 2, 4), range(2, 7), range(1, 7)):
        if 2*n <= rank + 2*r:
            paired_check(rank, roots[:r], n)
            count += 1
    for j in range(1, 33):
        mean_check(Q(j, 5))
    for j in range(1, 17):
        for sign in (1, -1):
            perturb(Q(j, 17), sign)
    print(count, "paired coefficient and cumulant checks")
    print("32 moment exponents and 32 hyperbolic factorizations passed")
