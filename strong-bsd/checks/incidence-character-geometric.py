"""Rational finite checks for incidence-character-geometric.md."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, gcd, prod


def cubic(v):
    x,y,z = v
    return y*y*z-x*(x-10*z)*(x-17*z)


def divisors(n):
    return [d for d in range(1,n+1) if n % d == 0]


def mobius(n):
    value = 1
    p = 2
    while p*p <= n:
        if n % p == 0:
            n //= p
            value = -value
            if n % p == 0:
                return 0
        p += 1
    return value if n == 1 else -value


def phi(n):
    return sum(gcd(j,n) == 1 for j in range(n))


def counts(q,m):
    """The unrestricted count uses m=(0,0,0)."""
    d = divisors(q)
    coeff = {a:sum(t*mobius(q//t) for t in d if a % t == 0) for a in d}
    val = 0
    for v in product(range(q),repeat=3):
        if sum(x*y for x,y in zip(v,m)) % q == 0:
            val += coeff[gcd(q,cubic(v))]
    return Q(val,q*q*phi(q))


def beta(K,poly):
    """Coefficients of P(D)B_K on [0,1], starting at x^0."""
    return [0]+[K*(-1)**(h-1)*comb(K-1,h-1)*sum(c*(-h)**i for i,c in enumerate(poly))
                for h in range(1,K+1)]


P0 = (1,-3)
P2 = (0,0,1,0,-9)


def evaluate(b,x):
    v = Q(0)
    for a in reversed(b):
        v = v*x+a
    return v


def weight(q,K,X,poly):
    b = beta(K,poly)
    return sum(evaluate(b,Q(k*q,X))/k for k in range(1,X//q+1))


def constants(n):
    u = sum(Q(1,h*2**h) for h in range(1,n+1))
    v = sum(Q(6,3*h+1)-Q(6,3*h+2) for h in range(n))
    return u,v


def tests():
    for K in (6,12,30):
        for poly in (P0,P2):
            b = beta(K,poly)
            assert evaluate(b,1) == 0
            for s in range(9):
                assert sum(Q(c,s+h) for h,c in enumerate(b) if h) == (
                    evaluate(poly,s)*Q(factorial(K)*factorial(s),factorial(K+s)))
            for X in (Q(12),Q(31,3)):
                for q in range(1,14):
                    # Reorder the finite sum by degree of the polynomial.
                    assert weight(q,K,X,poly) == sum(
                        c*Q(q,X)**h*sum(l**(h-1) for l in range(1,X//q+1))
                        for h,c in enumerate(b) if h)
    for n in (6,7,8):
        u,v = constants(n)
        j = n*(v-1+1/(2*u))//1
        assert 3*n <= j <= 4*n
        scales = [2**j*prod(Q(n+h,n) for h in range(1,n+1) if mask >> (h-1) & 1)
                  for mask in range(2**n)]
        for s in range(4):
            assert Q(sum(x**s for x in scales),2**n) == (
                2**(j*s)*prod((1+Q(n+h,n)**s)/2 for h in range(1,n+1)))
    print("Mellin moments, both weight polynomials and subset averages passed")

    number = 0
    for m in ((0,0,0),(1,0,0),(0,1,0),(0,0,1),(1,-2,3),(2,3,5)):
        values = {q:counts(q,m) for q in range(1,25)}
        assert values[1] == 1
        for q in values:
            for d in divisors(q):
                if 1 < d < q and gcd(d,q//d) == 1:
                    assert values[q] == values[d]*values[q//d]
                    number += 1
        for p in (2,3,5,7,11,13,17,19,23):
            total = sum(1 for x in product(range(p),repeat=3)
                        if sum(i*j for i,j in zip(x,m)) % p == 0 and cubic(x) % p == 0)
            projective = (total-1)//(p-1)
            if any(m):
                assert values[p] == Q(projective-1,p)
            else:
                assert values[p] == Q(projective-1-p,p)
            number += 1
    print(number,"multiplicativity and projective-count checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    tests()
