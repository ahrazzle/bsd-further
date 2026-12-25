#!/usr/bin/env python3
"""Exact checks for dependent pairs, the universal constant and the index."""

from fractions import Fraction as Q
from math import gcd, isqrt

P, Q0 = (1, 12), (8, 12)
TORSION = (None, (0, 0), (10, 0), (17, 0))

def add(P, R):
    if P is None or R is None:
        return R if P is None else P
    x, y = map(Q, P)
    X, Y = map(Q, R)
    if x == X and y == -Y:
        return None
    slope = ((3*x*x - 54*x + 170)/(2*y) if x == X else (Y-y)/(X-x))
    Z = slope*slope + 27 - x - X
    W = slope*(x-Z) - y
    assert W*W == Z*(Z-10)*(Z-17)
    return Z, W


def mul(a, R):
    if a < 0:
        return mul(-a, (R[0], -R[1])) if R is not None else None
    S = None
    for _ in range(a):
        S = add(S, R)
    return S


def denominator(R):
    assert R is not None
    d = R[0].denominator
    B = isqrt(d)
    assert B*B == d
    return B


def gcd_checks():
    compatible = obstructed = 0
    for R in (P, Q0, add(P, Q0), add(P, mul(-2, Q0))):
        for a, b in ((1, 1), (1, -1), (2, 3), (3, -4), (5, 2), (6, -5)):
            A, C = mul(a, R), mul(b, R)
            for T in TORSION:
                for U in TORSION:
                    V = add(mul(b, T), mul(-a, U))
                    B = gcd(denominator(add(A, T)), denominator(add(C, U)))
                    if V is None:
                        # For coprime a,b the common torsion translate is unique.
                        roots = [S for S in TORSION if mul(a, S) == T
                                 and mul(b, S) == U]
                        assert len(roots) == 1
                        assert B == denominator(add(R, roots[0]))
                        compatible += 1
                    else:
                        assert denominator(V) % B == 0
                        obstructed += 1
    print("Exact denominator identities", compatible,
          "nonzero torsion obstructions", obstructed)


def add_mod(p, R, S):
    if R is None or S is None:
        return S if R is None else R
    x, y = R
    X, Y = S
    if x == X and (y + Y) % p == 0:
        return None
    a, b = ((3*x*x - 54*x + 170, 2*y) if x == X else (Y-y, X-x))
    slope = a * pow(b, -1, p) % p
    Z = (slope*slope + 27 - x - X) % p
    return Z, (slope*(x-Z) - y) % p


def subgroup(p, generators):
    result, todo = {None}, [None]
    while todo:
        R = todo.pop()
        for A in generators:
            P0 = add_mod(p, R, A)
            if P0 not in result:
                result.add(P0)
                todo.append(P0)
    return result


def index_checks():
    for p in (19, 23, 29, 31, 37, 41, 43):
        free = subgroup(p, (P, Q0))
        full = subgroup(p, (P, Q0, *TORSION))
        classes = {frozenset(add_mod(p, R, T) for T in TORSION) for R in free}
        assert len(full) == 4*len(classes)
        print(f"p={p}, full generated index={len(full)}, "
              f"projected index={len(classes)}, generator image={len(free)}")


def constant_check(N):
    total = Q()
    for a in range(1, N+1):
        for b in range(1, N+1):
            if gcd(a, b) == 1:
                q = a*a + b*b
                total += Q(2, q*(q-1))
    lo = (total*10**6).__floor__()
    hi = ((total+Q(2, N*N))*10**6).__ceil__()
    print("Universal constant between", lo, "and", hi, "in millionths")
    assert 1000000 < lo < hi < 2000000


if __name__ == "__main__":
    gcd_checks()
    index_checks()
    constant_check(64)
