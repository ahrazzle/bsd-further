#!/usr/bin/env python3
"""Exact pencil, Fourier, and local-polynomial tests for y^2=x(x-10)(x-17)."""
from collections import defaultdict
from fractions import Fraction as Fr
from functools import cache
from math import comb, factorial, prod


def quartic(a, b):
    return 4*a*b*(a-10*b)*(a-17*b)


def directions(p, k):
    for x in range(p**k):
        yield x, 1
    for z in range(0, p**k, p):
        yield 1, z


@cache
def roots(p, k):
    M = p**k
    n = [0]*M
    for x in range(M):
        n[x*x % M] += 1
    return n


def count(p, k, F):
    return roots(p, k)[F % (p**k)]


@cache
def data(p):
    values = [count(p, 1, quartic(*v))-1 for v in directions(p, 1)]
    minus = values.count(-1)
    assert minus and minus + values.count(1) + values.count(0) == p+1
    return -sum(values), minus


def table(p, k, d, x, y):
    # v = p**d * (x,y), with (x,y) primitive unless d=k.
    # All entries below are multiplied by n_- to work over the integers.
    a, n = data(p)
    F = quartic(x, y)
    chi = count(p, 1, F)-1
    f = n*chi + a*int(chi == -1)
    g = n - (p+1)*int(chi == -1)
    if d == 0:
        value = f if k == 1 else n*(count(p,k,F)-count(p,k-1,F))
    elif k % 2 == 0:
        j = k//2
        value = n*p**j*(1,-a,p)[j]*int(d >= j)
    else:
        j = k//2
        beta = sum((-1)**(j-i)*u for i,u in enumerate((1,-a,p)) if i <= j)
        value = p**j * beta * g * int(d == j) if j else 0
    proj = n*(count(p,2,F)-count(p,1,F)) if k == 4 and d == 1 else 0
    return value, proj


def fourier(p, k):
    targets = [(0,0)]
    for i in range(k):
        targets.extend((x*p**i, y*p**i) for x,y in ((1,0),(0,1),(1,1),(10,1),(3,7)))
    base = table(p,k,k,0,0)
    sums = [list(base) for _ in targets]
    for d in range(k):
        q = p**(k-d)
        for x,y in directions(p,k-d):
            a,b = table(p,k,d,x,y)
            if a == b == 0:
                continue
            for i,(u,v) in enumerate(targets):
                r = x*v-y*u
                ram = q*int(r%q == 0)-(q//p)*int(r%(q//p) == 0)
                sums[i][0] += ram*a
                sums[i][1] += ram*b
    for (u,v), actual in zip(targets, sums):
        d = 0
        while d < k and u%p == v%p == 0:
            d += 1
            u //= p
            v //= p
        expected = [p**k*t for t in table(p,k,d,u,v)]
        assert actual == expected, (p,k,u,v,d,actual,expected)
    return len(targets)


def content_test(p, c):
    def coeff(i):
        return c[i] if i < len(c) else 0

    def beta(i):
        return sum((-1)**(i-j)*coeff(j) for j in range(i+1))

    r = []
    for k in range(13):
        s = sum(Fr(coeff(i),p**i) for i in range(k+1)) + Fr(beta(k),p**(k+1))
        r.append(s*Fr(p,p+1))
        check = r[k] - (Fr(p-1,p)*r[k-1] if k else 0) - (r[k-2]/p if k >= 2 else 0)
        assert check == Fr(coeff(k), p**k)
    return len(r)


def perturbation(p, K, L, b):
    # Row factors of the symmetric polynomial in section 7.
    h = defaultdict(int)
    for a in range(K+1):
        for c in range(L+1):
            h[a+c+b] += (-p)**a*(-1)**c*comb(K,a)*comb(L,c)
    y = defaultdict(Fr)
    prefactor = (-1)**K*Fr(p**(b-1),p**K)
    n = 0
    for i in sorted(h):
        for j in sorted(h):
            dij = prefactor*h[i]*h[j]
            cij = p**i * dij
            cji = p**j * dij
            assert cij * Fr(p**j,p**i) == cji
            y[i+j] += cij
        # Cumulative rows correspond to the successive content exponents.
        for z, order in ((Fr(1,p), K), (Fr(1), L)):
            for r in range(order):
                assert sum(t*z**(k-r)*Fr(factorial(k),factorial(k-r))
                           for k,t in y.items() if k >= r) == 0
                n += 1
    for w in (Fr(1), Fr(1,2), Fr(3,4)):
        # w stands for p**(-u).
        expected = w**(2*b+K)*(1-w)**(K+L)*(1-Fr(1,p)/w)**K*(1-w/p)**L/p
        assert sum(t*(w/p)**k for k,t in y.items()) == expected
    return n


if __name__ == "__main__":
    print("Fourier pairs tested", sum(fourier(p,k) for p,M in ((11,4),(19,3)) for k in range(1,M+1)))
    primes = (11,13,19,23,29,31,37,41,43,47,53,59,61,67,71,73)
    print("content coefficients", sum(content_test(p,c) for p in primes
          for c in ((1,), (1,-data(p)[0],p), (1,2,-3,4))))
    print("endpoint derivative checks", sum(perturbation(p,K,L,b)
          for p in (11,19,29) for K in range(1,5) for L in range(1,5) for b in (1,2,4)))
    for K,L in ((1,1),(2,1),(2,2),(3,4)):
        a = 2+K
        r = prod(Fr(a+i)**(-(-1)**i*comb(K+L,i)) for i in range(K+L+1))
        assert r > 1
        if K == L == 1:
            assert r == Fr(16,15)
    print("four binomial multipliers passed")
