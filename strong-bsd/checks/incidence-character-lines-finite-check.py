#!/usr/bin/env python3
"""Finite local checks for the projected plane-cubic transform."""
from collections import defaultdict
from fractions import Fraction as Fr
from itertools import product
from math import gcd


def F(x, y, z):
    return x*(x-10*z)*(x-17*z)-y*y*z


def tuples(q):
    return product(range(q), repeat=3)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def ram(p, q, x):
    return q*int(x % q == 0)-(q//p)*int(x % (q//p) == 0)


def scale(q, d, X):
    return tuple(d*x % q for x in X)


LINES = ((1, 0, -1), (0, 1, 0), (0, 0, 1),
         (119, -24, 169), (2, 1, 6), (1, 7, -9))
POINTS = ((0, 1, 0), (1, 12, 1), (8, 12, 1), (10, 0, 1))
OFF = ((3, 4, 1), (1, 0, 1), (1, 2, 3))
BAD = (2, 5, 7, 17)


def project(q, p, r, m, RX):
    return sum(v for X, v in RX.items() if r*dot(X, m) % q == 0)


def verify(p):
    assert not any(F(*P) for P in POINTS)
    assert all(F(*P) for P in OFF)
    out = [0]*4
    H = {m: [0] for m in LINES}
    J = {m: [Fr(1)] for m in LINES}
    D = [Fr(1)]
    k = 0
    q = 1
    while p*q <= 27:
        q *= p
        k += 1
        phi = q-q//p
        RX = {x: ram(p, q, F(*x)) for x in tuples(q)}
        D.append(Fr(sum(RX.values()), phi*q**2))
        if p not in BAD:
            a = p - sum(F(x, y, 1) % p == 0 for x, y in product(range(p), repeat=2))
            assert D[k] == (1, Fr(-a, p), Fr(1, p))[k % 3]
        for m in LINES:
            roots = sum(F(*X) % q == 0 and dot(m, X) % q == 0
                        and gcd(*X, p) == 1 for X in tuples(q))
            assert roots % phi == 0
            H[m].append(roots//phi)
            J[m].append(Fr(project(q, p, 1, m, RX), phi*q**2))
            target = Fr(H[m][k]-H[m][k-1], q)
            target += Fr(-1, p) if k == 1 else Fr(1, p*p) if k == 2 else 0
            if k >= 3:
                target += J[m][k-3]/(p*p)
            assert J[m][k] == target
            out[0] += 1
        for u in range(min(2, k)+1):
            r = p**u
            K = defaultdict(int)
            for g in range(q):
                for X, w in RX.items():
                    if w:
                        K[scale(q, r*g, X)] += w
            def coeff(v):
                return Fr(K[v], phi*q**3)
            if q <= 9:
                # Orthogonality check in the other Fourier direction.
                table = {m: project(q, p, r, m, RX) for m in tuples(q)}
                for v in POINTS+OFF+((0, 0, 0),):
                    z = sum(weight*ram(p, q, dot(m, v)) for m, weight in table.items())
                    assert coeff(scale(q, 1, v)) == Fr(z, phi**2*q**5)
                    out[1] += 1
            beta = Fr(phi, q**3)
            hi = min(k-u, (k-1)//3)
            tail = sum((p**b-p**b//p)*D[k-3*b] for b in range(hi+1))
            first = beta*sum(p**(2*j) for j in range(u, 2*k//3+1))
            assert coeff((0, 0, 0)) == r*(first+tail/q)
            out[2] += 1
            for P in POINTS+OFF:
                if p not in BAD and not F(*P):
                    for ell in range(k):
                        value = beta*r*sum(p**(2*j) for j in range(u, 2*ell//3+1))
                        assert coeff(scale(q, p**ell, P)) == value
                        out[3] += 1
                value = 0 if u else Fr(ram(p, q, F(*P)), q**3)
                assert coeff(scale(q, 1, P)) == value
                out[3] += 1
    return out


if __name__ == "__main__":
    counts = [verify(p) for p in (2, 3, 5, 7, 11, 13, 17, 19, 23)]
    print("projection, inverse transform, origin, primitive or rational")
    print([sum(x) for x in zip(*counts)])
