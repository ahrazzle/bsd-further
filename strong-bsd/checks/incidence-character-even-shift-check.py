#!/usr/bin/env python3
"""Exact local identities for incidence-character-even-shift.md."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt


def mul(a, b):
    """Multiply two series modulo r^3."""
    return tuple(sum(a[j] * b[i-j] for j in range(i+1)) for i in range(3))


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def power(a, k):
    assert a[0] == 1
    return (1, k*a[1], k*a[2] + k*(k-1)*Q(1, 2)*a[1]**2)


def log2(a):
    """Coefficient of r^2 in log(a)."""
    assert a[0] == 1
    return a[2] - a[1]**2 * Q(1, 2)


def euler(lam, x, sign, k):
    return power((1, -sign*lam*x, x*x), -k)


def expect(lam, f):
    # r = 1/sqrt(p), m = -lam*r/(1 - 3*r^2).
    return add(*(mul((Q(1, 2), -sign*lam*Q(1, 2), 0), f(sign))
                 for sign in (1, -1)))


def series_check(lam, x, y, k):
    b, h, d = k*(3-k)/2, k*(k+1)/2, k*(k-1)/2
    assert 2*k - b == h and k - d == b and h - k == d
    m = expect(lam, lambda e: euler(lam, x, e, k))
    z1, b1 = (1, 0, x), (1, 0, (lam**2 - 1)*x)
    z2, b2 = (1, 0, x*x), (1, 0, (lam**2 - 1)*x*x)
    q = mul(power(mul(z1, b1), -k), mul(power(z2, d), power(b2, h)))
    assert m == q
    m0 = expect(lam, lambda e: euler(lam, 1, e, k))
    ratio = mul(euler(lam, 1, 1, k), power(m0, -1))
    u = (1, x*ratio[1], x*ratio[2])
    assert mul(mul(u, euler(lam, x, 1, -k)), q) == (1, 0, 0)
    mix = expect(lam, lambda e: mul(euler(lam, x, e, Q(-1, 2)),
                                    euler(lam, y, e, Q(-1, 2))))
    sx = expect(lam, lambda e: euler(lam, x, e, -1))
    sy = expect(lam, lambda e: euler(lam, y, e, -1))
    assert log2(mix) - (log2(sx) + log2(sy))/2 == -lam**2 * (x-y)**2 / 8


def prime_check(p):
    def legendre(n):
        v = pow(n, (p-1)//2, p)
        return -1 if v == p-1 else v

    a = -sum(legendre(x*(x-10)*(x-17)) for x in range(p))
    m = Q(-a, p-3)
    nu = {e: (1+e*m)/2 for e in (1, -1)}
    ell = {e: Q(p, p+1-e*a) for e in nu}
    for k in (-3, -1, 0, 1, 2, 3):
        mass = sum(nu[e]*ell[e]**k for e in nu)
        tilt = {e: nu[e]*ell[e]**k/mass for e in nu}
        for x in (Q(0), Q(1, 5), Q(2, 3), Q(1)):
            f = {e: 1+x*(e-m)/(1+m) for e in nu}
            for e in nu:
                assert nu[e]*f[e] == (1-x)*nu[e] + x*(e == 1)
            u = sum(f[e]*tilt[e] for e in nu)
            assert u == 1-x+x*ell[1]**k/mass
            if x == 1:
                assert u * mass * ell[1]**(-k) == 1


if __name__ == "__main__":
    primes = [p for p in range(11, 300) if p != 17
              and all(p % j for j in range(2, isqrt(p)+1))]
    for p in primes:
        prime_check(p)
    count = 0
    for args in product(map(Q, [-2, "-1/3", 0, "4/5", 2]),
                        map(Q, [0, "1/3", 1]), map(Q, [0, "2/5", 1]),
                        map(Q, [-3, -1, "-1/2", 0, "1/2", 1, 2, 3])):
        series_check(*args)
        count += 1
    print(len(primes), "primes, 6 exponents, 4 sign tilt parameters")
    print(count, "truncated series tests of all quadratic coefficients")
