"""Torsion norms, finite Poincare entries and real growth.

Run with Python 3 and cypari2. The finite checks use integer arithmetic
after obtaining exact rational points from PARI. The real diagnostics
at the end are not enclosures.
"""
from functools import cache
from math import gcd, isqrt, log

from cypari2 import Pari


PARI = Pari()
PARI("default(nbthreads,1)")
PARI.allocatemem(64 << 20,512 << 20,silent=True)
MODEL = [0, -27, 0, 170, 0]
E = PARI.ellinit(MODEL)
P = [[1, 12], [8, 12]]
T = [[0, 0], [10, 0], [17, 0]]


def denominator(point):
    q = int(PARI.denominator(point[0]))
    d = isqrt(q)
    assert d*d == q
    return d


def scaled_division(point, n, modulus=None):
    """d^(n^2-1) psi_n at a rational point, with odd n."""
    d = denominator(point)
    x, y = int(point[0]*d**2), int(point[1]*d**3)
    assert y*y == x*(x-10*d*d)*(x-17*d*d)
    b2, b4, b8 = -108*d**2, 340*d**4, -(170*d**4)**2
    u3 = 3*x**4 + b2*x**3 + 3*b4*x**2 + b8
    u4 = 2*x**6 + b2*x**5 + 5*b4*x**4 + 10*b8*x**2 + b2*b8*x + b4*b8
    y4 = (2*y)**4

    @cache
    def value(i):
        # Divide even division polynomials symbolically by psi_2.
        if i <= 4:
            z = [0, 1, 1, u3, u4][i]
        elif i % 2 == 0:
            j = i//2
            z = value(j)*(value(j+2)*value(j-1)**2 - value(j-2)*value(j+1)**2)
        else:
            j = i//2
            a = value(j+2)*value(j)**3
            b = value(j-1)*value(j+1)**3
            z = a-y4*b if j % 2 else y4*a-b
        return z % modulus if modulus else z

    assert n > 0 and n % 2 == 1
    return value(n)


def entry(row, column, torsion, n, q=None):
    b = E.elladd(column, torsion)
    a = scaled_division(E.ellsub(row, b), n, q)
    c = scaled_division(E.elladd(row, b), n, q)
    if q:
        assert a*c % q
        return a*pow(c, -1, q) % q
    return (log(abs(c))-log(abs(a)))/(2*(n*n-1))


def clean_checks():
    rows = [
        (3, 19, 2, 16, [0, 2, 2, 1]),
        (5, 11, 2, 16, [1, 1, 1, 4]),
        (7, 29, 2, 36, [4, 2, 2, 0]),
        (11, 23, 5, 32, [5, 0, 0, 5]),
        (13, 53, 2, 64, [2, 12, 12, 6]),
    ]
    for p, q, g, h, target in rows:
        assert q + 1 - int(E.ellap(q)) == h
        n = 1 + q*h*((-pow(q*h, -1, p)) % p)
        assert n % p == 0 and n % (q*h) == 1
        # Test each supplied character value by its p-th root of unity.
        assert (q-1)%p == 0
        generator = pow(g,(q-1)//p,q)
        assert generator!=1 and pow(generator,p,q)==1
        for t in T:
            residues = [entry(a,b,t,n,q) for a in P for b in P]
            for z,r in zip(residues,target,strict=True):
                assert pow(z,(q-1)//p,q)==pow(generator,2*(n*n-1)*r,q)
        print("clean", p, q, n, target)


def strict_checks():
    q, h, n = 331, 308, 13
    assert q+1-int(E.ellap(q)) == h and gcd(n, h) == 1 and n % 11 == 2
    red = PARI.ellinit(MODEL, q)
    assert all(int(red.ellorder(a)) == 154 for a in P)
    assert red.ellmul(P[0], 77) != red.ellmul(P[1], 77)
    columns = [(10, -2), (4, 30)]
    assert columns[0][0]*columns[1][1]-columns[0][1]*columns[1][0] == h
    residues = []
    for x, y in columns:
        point = E.elladd(E.ellmul(P[0], x), E.ellmul(P[1], y))
        assert denominator(point) % q == 0
        twice = E.ellmul(point, 2)
        for a in P:
            a2 = E.ellmul(a, 2)
            top = denominator(E.ellsub(twice, a2))
            bottom = denominator(E.ellsub(twice, a))*denominator(a2)
            w = top*pow(bottom, -1, q) % q
            z = pow(w, n*n-1, q)
            assert all(entry(a, point, t, n, q) == z for t in T)
            residues.append(z)
    assert residues == [189,279,293,214]
    print("strict", q, n, "column order", residues)


def main():
    clean_checks()
    strict_checks()
    for n in (9, 19, 41):
        print("real diagnostic", n, [round(entry(a, b, T[1], n), 7)
                                     for a in P for b in P])


if __name__ == "__main__":
    main()
