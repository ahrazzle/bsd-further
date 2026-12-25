#!/usr/bin/env python3
"""Exact checks of the sharp growth constructions for the Fourier pencil."""
from collections import defaultdict
from fractions import Fraction as Fr
from itertools import product
from math import comb, factorial, prod


def polynomial(p, K, L):
    a = defaultdict(int)
    for i, j in product(range(K+1), range(L+1)):
        a[i+j] += (-p)**i*(-1)**j*comb(K,i)*comb(L,j)
    return a


def rectangles(p, K, L, m):
    """At depth k return a linear combination of coordinate subgroups."""
    h = polynomial(p,K,L)
    pref = (-1)**K*Fr(p)**(m-K-1)
    terms = defaultdict(Fr)
    for i,j in product(h, repeat=2):
        k = m+i+j
        terms[(k, m//2+i, (m+1)//2+i)] += pref*p**i*h[i]*h[j]
    return terms


def coefficient(f, j):
    return f.get(j, 0)


def derivative(f, t, order):
    return sum(x*t**(k-order)*Fr(factorial(k),factorial(k-order))
               for k,x in f.items() if k >= order)


def verify(p, K, L, m):
    N = m+2*K+L
    terms = rectangles(p, K, L, m)
    transformed = defaultdict(Fr)
    for (k,b,c), x in terms.items():
        transformed[(k,k-c,k-b)] += x*Fr(p)**(k-b-c)
        assert b >= 1 and c >= 1 and k >= m
        if m >= K+1:
            assert x.denominator == 1
    assert terms == transformed
    f = defaultdict(Fr)
    for i in range(K+L+1):
        for (k,b,c), x in terms.items():
            if b == m//2+i:
                f[k] += x
        for t, bound in ((Fr(1,p),K), (Fr(1),L)):
            assert all(derivative(f,t,r) == 0 for r in range(bound))
    for t, bound in ((Fr(1,p),K+L), (Fr(1,p*p),K)):
        assert all(derivative(f,t,r) == 0 for r in range(bound))
    for x in (Fr(1),Fr(1,2),Fr(3,4),Fr(5,3)):
        lhs = sum(t*(x/p)**k for k,t in f.items())
        rhs = x**(m+K)*(1-x)**(K+L)*(1-Fr(1,p)/x)**K*(1-x/p)**L/p
        assert lhs == rhs

    # Every individual monomial is bounded by the claimed p-power.
    sharp = False
    for a,b,d,e in product(range(K+1),range(L+1),range(K+1),range(L+1)):
        i,j = a+b,d+e
        k = m+i+j
        exponent = m-K-1+i+a+d
        assert N*exponent <= (N-1)*k
        sharp |= N*exponent == (N-1)*k
        assert 2*exponent-k <= 2*(m//2+i)
    assert sharp
    # Exact leading signed depth coefficient as a polynomial in p^(-1).
    tau_p = (-1)**(K+L)*coefficient(f,N)/p**(N-1)
    predicted = Fr(0)
    for j in range(K+1):
        for l in range(j,L+1):
            predicted += Fr(comb(K,j)*comb(L,l)*comb(K+L,l-j),p**(j+l))
    assert tau_p == predicted
    return 1


def direct_fourier(p, K, L, m):
    terms = rectangles(p,K,L,m)
    tested = 0
    for k in sorted(set(k for k,b,c in terms)):
        q = p**k
        def value(x,y):
            return sum(t for (d,b,c), t in terms.items()
                       if k == d and x%(p**b) == y%(p**c) == 0)
        support = [(x,y,t) for x,y in product(range(q), repeat=2)
                   if (t := value(x,y)) != 0]
        for r,s in ((0,0),(1,0),(0,p),(p,0),(p,p*p),(p*p,p),(p,p)):
            spectrum = [Fr(0)]*q
            for x,y,t in support:
                spectrum[(x*s-y*r)%q] += t
            spectrum[0] -= q*value(r,s)
            # Sum of coefficients times primitive q-th roots vanishes
            # exactly when the polynomial is a multiple of Phi_{p^k}.
            assert all(spectrum[i] == spectrum[i%(q//p)] for i in range(q))
            tested += 1
    return tested


if __name__ == "__main__":
    print("tables", sum(verify(p,K,L,m) for p,K,L,m in
          product((3,11,19), range(1,5), range(4), range(2,8))))
    print("direct Fourier targets", sum(direct_fourier(*data) for data in
          ((3,1,0,2), (2,1,0,3), (2,1,1,2))))
    for a,n,ratio in ((3,1,Fr(4,3)),(3,2,Fr(16,15))):
        assert prod(Fr(a+i)**(-(-1)**i*comb(n,i)) for i in range(n+1)) == ratio
    print("two multiplier examples verified")
