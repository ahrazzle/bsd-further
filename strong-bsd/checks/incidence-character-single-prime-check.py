#!/usr/bin/env python3
"""Exact checks for the single-prime plane-cubic discrepancy."""
from fractions import Fraction as Fr
from itertools import permutations, product
from math import gcd, lcm


def add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u:
        if y == -v:
            return None
        m = (3*x*x - 54*x + 170)/(2*y)
    else:
        m = (y-v)/(x-u)
    z = m*m + 27 - x - u
    return z, m*(x-z) - y


def point(x, y):
    assert y*y == x*(x-10)*(x-17)
    return (Fr(x), Fr(y))


def neg(P):
    return P if P is None else (P[0], -P[1])


GEN = tuple(point(*xy) for xy in ((1, 12), (8, 12), (0, 0), (10, 0)))

def F(P):
    x, y, z = P
    return x*(x-10*z)*(x-17*z)-y*y*z


def dot(P, Q):
    return sum(a*b for a, b in zip(P, Q))


def cross(P, Q):
    x, y, z = P
    a, b, c = Q
    return y*c-z*b, z*a-x*c, x*b-y*a


def normalize(P):
    d = gcd(*P)
    sgn = 1 if next(x for x in P if x) > 0 else -1
    return tuple(sgn*x//d for x in P)


def projective(P):
    if P is None:
        return (0, 1, 0)
    x, y = P
    d = lcm(x.denominator, y.denominator)
    return normalize((int(d*x), int(d*y), d))


def rational_geometries():
    S = {None}
    for _ in range(3):
        S |= {add(P, Q) for P in S for Q in GEN+tuple(map(neg, GEN))}
    points = sorted(S, key=lambda P: projective(P))
    kinds = [0, 0, 0, 0]
    for P, Q in product(points, repeat=2):
        R = neg(add(P, Q))
        triple = list(map(projective, (P, Q, R)))
        a, b, c = triple
        if P == Q:
            x, y, z = a
            m = normalize((3*x*x-54*x*z+170*z*z, -2*y*z,
                           -27*x*x+340*x*z-y*y))
        else:
            m = normalize(cross(a, b))
        kinds[len(set(triple))] += 1
        assert all(F(t) == dot(m, t) == 0 for t in triple)
        i = next(i for i, x in enumerate(m) if x)
        for w in ((1, 2, 1), (0, 3, 7), (2, -5, 3), (1, 0, -1)):
            v = cross(w, m)
            acc = 1
            for t in triple:
                num = cross(v, t)[i]
                assert num % m[i] == 0
                acc *= num//m[i]
            assert abs(acc) == abs(F(v))
    return kinds[1:]


def prime_check(p):
    allx = list(product(range(p), repeat=3))
    cone = [X for X in allx if F(X) % p == 0]
    projective_points = [X for X in cone if next((t for t in X if t), 0) == 1]
    n = len(projective_points)
    a = p+1-n
    num = 0
    assert len(cone) == 1+(p-1)*n
    for m in allx[::max(1, len(allx)//500)]:
        if not any(m):
            continue
        # Average over unit multiples of X.
        total = sum(p*int(dot(m, X) % p == 0)-1 for X in cone)
        H = sum(dot(m, X) % p == 0 for X in projective_points)
        assert total == (p-1)*(p*(H-1)+a)
        num += 1
    return num


def orbit_check():
    n = 0
    for degree in (1, 2, 3):
        perms = list(permutations(range(degree)))
        for choices in product(range(2), repeat=len(perms)-1):
            group = {perms[0]} | {g for g, bit in zip(perms[1:], choices) if bit}
            if any(tuple(a[i] for i in b) not in group for a, b in product(group, repeat=2)):
                continue
            fixed = sum(sum(i == j for i, j in enumerate(g)) for g in group)
            rational = sum(all(g[j] == j for g in group) for j in range(degree))
            assert fixed-len(group) == len(group)*(rational-int(rational == degree))
            n += 1
    return n


if __name__ == "__main__":
    print("split triples by support size", rational_geometries())
    print("finite Fourier identities", sum(prime_check(p) for p in (3, 11, 13, 19, 23)))
    print("orbit identities", orbit_check())
    weights = (Fr(8, 3), -2, Fr(1, 3))
    assert [sum(w*a**i for w, a in zip(weights, (1, 2, 4))) for i in range(3)] == [1, 0, 0]
