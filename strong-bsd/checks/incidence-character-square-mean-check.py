#!/usr/bin/env python3
"""Local and normalization checks for incidence-character-square-mean.md."""
from fractions import Fraction as Q
from math import isqrt
from itertools import product

S = {2, 3, 5, 7, 11, 17}


def legendre(a, p):
    x = pow(a, (p-1)//2, p)
    return -1 if x == p-1 else x


def npts(p):
    return p+1+sum(legendre(x*(x-10)*(x-17), p) for x in range(p))


def local(p):
    a = p+1-npts(p)
    nu = {0: Q(1, p+1), 1: Q(p, 2*p+2), -1: Q(p, 2*p+2)}
    raw = {0: Q(1, p), 1: Q(p-1, 2*p), -1: Q(p-1, 2*p)}
    ell = {e: Q(p, p-e*a+e*e) for e in nu}
    m0 = sum(nu[e]*ell[e]**2 for e in nu)
    for x in (Q(0), Q(1, 4), Q(2, 3), Q(1)):
        f = {e: 1-x+x*(e == 1)/nu[1] for e in nu}
        assert sum(nu[e]*f[e] for e in nu) == 1
        assert sum(raw[e]*f[e] for e in raw) == 1-x/p**2
        assert sum(raw[e]*f[e]*e for e in raw) == x*(1-Q(1, p*p))
        u = sum(nu[e]*f[e]*ell[e]**2 for e in nu) / m0
        assert u == 1-x+x*ell[1]**2/m0
        y = x*x/p
        # Z times the cube of the symmetric square, at argument x^2/p.
        bp = 1/((1-y)*(1-(Q(a*a, p)-2)*y+y*y))
        qp = bp**3/(1-y)
        ratio = u*(1-a*x/p+y)**2*qp
        if x == 1:
            assert ratio == qp/m0
        assert ratio > 0


def taper(u):
    return 2*max(1-u, 0) - max(1-2*u, 0)


def fields(w, base_order, twist_order):
    # Symbolic order variables for the isogeny identity, not computed Sha.
    field_order = Q(4)**(w-3)*base_order*twist_order
    assert Q(4, 16)*field_order == 4**w*Q(base_order, 16)*Q(twist_order, 16)
    x = Q(71, 60)
    for factor in (1, 14, 1201):
        floor = int(factor*x)
        i = floor*16**w*twist_order**2
        j = floor*field_order**2
        assert 16**3*j == base_order**2*i
        assert Q(i*i, 16**3*j) == Q(i, base_order**2)


if __name__ == "__main__":
    assert npts(3) == 4 and npts(11) == 16
    for d in (6169, 7561, 9529, 9601, 12049):
        assert d % 8 == 1
        assert all(legendre(d, p) == 1 for p in S if p != 2)
        assert all(d % (p*p) for p in range(2, isqrt(d)+1))
    primes = [p for p in range(19, 300)
              if all(p % j for j in range(2, isqrt(p)+1))]
    for p in primes:
        local(p)
    for j in range(101):
        u = Q(j, 80)
        assert taper(u) == min(1, max(0, 2-2*u))
        for r in range(1, 13):
            if r*u <= Q(1, 2):
                assert taper(r*u) == taper(u)**r
    for args in product(range(1, 10), (1, 9, 25), (16, 64, 144)):
        fields(*args)
    print("torsion reductions, 5 discriminants,", len(primes), "local factors")
    print("101 taper checks and 243 symbolic weighted-field identities passed")
