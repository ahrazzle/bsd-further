#!/usr/bin/env python3
"""Finite checks and an integer interval for L(E^(101),1), with no BSD input."""
from fractions import Fraction as Q
from math import gcd, isqrt
from itertools import product


def is_prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p)+1))


def legendre(n, p):
    v = pow(n, (p-1)//2, p)
    return -1 if v == p-1 else v


def trace(p):
    if p == 2:
        return 0
    chars = [0] + [-1]*(p-1)
    for x in range(1, (p+1)//2):
        chars[x*x % p] = 1
    return -sum(chars[x*(x-10)*(x-17) % p] for x in range(p))


def twist_coefficients(n):
    a = [0]*(n+1)
    a[1] = 1
    for p in range(2, n+1):
        if not is_prime(p):
            continue
        ap = trace(p)*legendre(p, 101)
        x, prev, cur = p, 1, ap
        while x <= n:
            for j in range(1, n//x+1):
                if j % p:
                    a[j*x] = a[j]*cur
            prev, cur = cur, ap*cur - (0 if 19040*101 % p == 0 else p)*prev
            x *= p
    return a


def atan_inv(p):
    s = sum(Q((-1)**j, (2*j+1)*p**(2*j+1)) for j in range(12))
    return s, s+Q(1, 25*p**25)


def nonvanishing(n):
    assert legendre(19040, 101) == 1
    a = twist_coefficients(n)
    den = 10**18
    u, v = atan_inv(5)
    w, x = atan_inv(239)
    lo, hi = 16*u-4*x, 16*v-4*w
    root = isqrt(19040*den**2)
    left, right = 2*lo*den/((root+1)*101), 2*hi*den/(root*101)
    assert 0 < left < right < 1
    # Alternating Taylor bounds through degrees 5 and 6.
    def expm(x, order):
        t = s = Q(1)
        for j in range(1, order+1):
            t = -t*x/j
            s += t
        return s
    qlo = int(den*expm(right, 5))
    qhi = int(den*expm(left, 6))+1
    assert qhi-qlo <= 3 and qhi < den
    lo = hi = den
    amin = amax = 0
    for j in range(1, n+1):
        lo = lo*qlo//den
        hi = (hi*qhi+den-1)//den
        assert abs(a[j]) <= 2*j
        amin += min(2*a[j]*lo, 2*a[j]*hi)//j
        amax += max(2*a[j]*lo, 2*a[j]*hi)//j + 1
    tail = 4*hi*qhi//(den-qhi)+1
    lower, upper = (amin-tail)*100//den, (amax+tail)*100//den+1
    assert lower > 0
    print("100 L(E^(101),1) lies between", lower, "and", upper)


def local(p):
    a = trace(p)
    b = a*legendre(101, p)
    law = {0: Q(1, p+1), 1: Q(p, 2*(p+1)), -1: Q(p, 2*(p+1))}
    counts = {e: 0 for e in law}
    for d in range(1, p*p):
        counts[legendre(-d, p)] += 1
    assert all(Q(counts[e], p*p-1) == law[e] for e in law)
    mult = {e: Q(p*p, (p-e*a+e*e)*(p-e*b+e*e)) for e in law}
    mass = sum(law[e]*mult[e] for e in law)
    for x in (Q(0), Q(1, 5), Q(1, 2), Q(1)):
        f = {e: 1-x+x*(e == 1)/law[1] for e in law}
        assert sum(law[e]*f[e] for e in law) == 1
        changed = sum(law[e]*f[e]*mult[e] for e in law)
        assert changed == (1-x)*mass + x*mult[1]
        if x == 1:
            assert changed*(p+1-a)*(p+1-b) == p*p


def gauss(p, e, k):
    # Reduce the left and right sides as polynomials at a primitive p^e-th root.
    n = p**e
    c = [0]*n
    for r in range(n):
        c[k*r % n] += legendre(r, p)**e
    if e % 2 == 0:
        c[0] -= n*(k % n == 0) - (n//p)*(k % (n//p) == 0)
    elif k % (n//p) == 0:
        for j in range(p):
            c[j*(n//p)] -= (n//p)*legendre(j*(k//(n//p)), p)
    assert all(c[j] == c[j % (n//p)] for j in range(n))


if __name__ == "__main__":
    nonvanishing(24000)
    primes = [p for p in range(3, 150) if is_prime(p) and 19040*101 % p]
    for p in primes:
        local(p)
    for p, e, k in product((3, 5, 7, 11), (1, 2, 3), range(30)):
        gauss(p, e, k)
    print(len(primes), "local laws and 360 exact Gauss identities passed")
