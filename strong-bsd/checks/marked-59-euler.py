"""Verify sample Frobenius lifts and integer convolution coefficients.

Only cypari2 is needed. No high-multiple rational points are used.
"""
from itertools import combinations
from math import gcd, prod

from cypari2 import Pari


P = Pari()
P("default(nbthreads,1)")
P.allocatemem(64 << 20,512 << 20,silent=True)
MODEL = [0, -27, 0, 170, 0]
POINTS = [[1, 12], [8, 12]]
BAD = {2, 5, 7, 17}
SKIP = BAD | {3, 11}


def matrix(a, b, c, d):
    return P.matrix(2, 2, [a, b, c, d])


def combine(curve, col0, col1):
    return curve.elladd(curve.ellmul(POINTS[0], int(col0)),
                        curve.ellmul(POINTS[1], int(col1)))


def image(curve, basis, j):
    return combine(curve, basis[0, j], basis[1, j])


# Matrices of 1-F, given in the preceding column basis at every step.
ASCENDING = [(-8,14,-8,12),(6,8,-8,-8),(0,16,-2,10),(-4,42,-2,12),
             (-624,926,-406,602)]
DESCENDING = [(-144,8938,-2,122),(-8,82,-2,16),(6,2,-4,4),(0,8,-2,-2),
              (0,8,-2,4)]


def lift(primes,cert):
    basis = P.matid(2)
    degree = 1
    traces = []
    for q,entries in zip(primes,cert,strict=True):
        curve = P.ellinit(MODEL, q)
        h = int(curve.ellcard())
        a = q+1-h
        s = matrix(*entries)
        f = P.matid(2)-s
        assert f.trace() == a and f.matdet() == q and s.matdet() == h
        basis = basis*s
        assert all(image(curve,basis,j)==[0] for j in range(2))
        degree *= h
        assert basis.matdet() == degree
        traces.append(a)
    basis = basis.mathnf()
    for q in primes:
        curve = P.ellinit(MODEL, q)
        assert all(image(curve, basis, j) == [0] for j in range(2))
    print("primes", primes, "traces", traces, "det", degree, "HNF", basis)
    return degree,basis


def coefficients(bound):
    curve = P.ellinit(MODEL)
    a = [0] + list(map(int, curve.ellan(bound)))
    assert [a[q] for q in (2, 3, 5, 7, 11, 17)] == [0, 0, -1, -1, -4, -1]
    h = {q: q+(q not in BAD)-a[q] for q in range(2, bound+1) if P.isprime(q)}
    c = [0]*(bound+1)
    for j in range(1, bound+1):
        factors = [(int(q), int(r)) for q, r in zip(*P.factor(j))]
        c[j] = prod(q**(r-1)*(h[q]-int(q not in BAD and r == 1))
                    for q, r in factors)
        primes = [q for q, _ in factors if q not in SKIP]
        singles = [q for q, r in factors if q not in SKIP and r == 1]
        fixed = prod(q**(r-1) for q, r in factors)
        fixed *= prod(h[q]-int(q not in BAD and r == 1)
                      for q, r in factors if q in SKIP)
        packet = sum((-1)**k*prod(h[q] for q in primes if q not in remove)
                     for k in range(len(singles)+1)
                     for remove in combinations(singles, k))
        assert c[j] == fixed*packet
        m = prod(primes)
        t = 2*m*prod(h[q] for q in primes)
        while t % 11 == 0:
            t //= 11
        base = 1 + t*pow(t, -1, 11)
        n = base + 11*t*((j**10-base)//(11*t)+1)
        assert n > j**10 and n % 11 == 2 and n % t == 1
        assert gcd(n, m*prod(h[q] for q in primes)) == 1
    out = [0]*(bound+1)
    for d in range(1, bound+1):
        for k in range(1, bound//d+1):
            out[d*k] += a[d]*c[k]
    assert out == list(range(bound+1))
    print("integer convolution and packet coefficients through", bound)


def main():
    primes = [13, 19, 23, 29, 331]
    a,b = lift(primes,ASCENDING)
    c,d = lift(primes[::-1],DESCENDING)
    assert a == c == 90832896 and b != d
    coefficients(4096)


if __name__ == "__main__":
    main()
