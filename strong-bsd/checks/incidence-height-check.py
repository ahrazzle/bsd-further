"""Exact finite check of the local kernels used in incidence-height-mean.md.

The small illustrative shear is independent of the general construction
allowing an arbitrarily large initial set of excluded primes.
"""
from math import isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def legendre(n, p):
    return {0: 0, 1: 1, p-1: -1}[pow(n, (p-1)//2, p)]


def check_single():
    assert legendre(4*3**3-4*3+1, 5) == -1
    assert (3**2+1) % 5 == 0
    print("single-mean mask at 5 passed")


def check_family():
    m, p = 2, 863
    generators = (2, 37, 41, 1601)
    assert prime(p) and all(prime(j) for j in generators)
    assert p % 8 == 7 and all(legendre(j, p) == 1 for j in generators)
    assert legendre(m*m+1, p) == -1
    points = [(a, 1) for a in range(p)] + [(1, 0)]
    star = (m, p)

    def norm_class(j):
        a, b = points[j]
        return legendre(a*a+b*b, p)

    def incident(i, j):
        a, b = points[i]
        c, d = points[j]
        a -= m*b
        return (a*a*d*d-a*b*c*c-b*b*(c*d+d*d)) % p == 0

    chars = [norm_class(j) for j in range(p+1)]
    assert chars.count(1) == chars.count(-1) == (p+1)//2
    curve = {(i, j) for i in range(p+1) for j in range(p+1) if incident(i, j)}
    assert star in curve
    x0 = next(i for i in range(p+1) if not any(a == i for a, _ in curve))

    def opposite(i):
        return next(j for j in range(p+1) if chars[i] != chars[j] and (i, j) not in curve)

    t, n = (x0, opposite(x0)), (m, opposite(m))
    masks = ({t: 1}, {n: 1, t: -1}, {star: 1, n: -1})
    matrix = []
    for mask in masks:
        assert all(chars[i] != chars[j] for i, j in mask)
        valT = sum(mask.values())
        valN = sum(v for (x, y), v in mask.items() for i, j in curve if i == x)
        valR = sum(mask.get(pair, 0) for pair in curve)
        matrix.append([valT, valN, valR])
    assert matrix[0] == [1, 0, 0]
    assert matrix[1][0] == matrix[1][2] == 0 and matrix[1][1] > 0
    assert matrix[2] == [0, 0, 1]
    print("ell", p, "incidence count", len(curve), "support", t, n, star)
    print("residue masks, integral sums", matrix)


if __name__ == "__main__":
    check_single()
    check_family()
