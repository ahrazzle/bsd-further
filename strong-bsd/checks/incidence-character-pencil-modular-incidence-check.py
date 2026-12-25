#!/usr/bin/env python3
"""Projective incidence, integral compositions and local polynomial checks."""

from math import comb


def rank_mod(rows, p):
    a = [list(r) for r in rows]
    k = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(k, len(a)) if a[i][j] % p), None)
        if pivot is not None:
            a[pivot], a[k] = a[k], a[pivot]
            c = pow(a[k][j], -1, p)
            a[k] = [c*x % p for x in a[k]]
            for i in range(k+1, len(a)):
                a[i] = [(x-a[i][j]*y) % p for x, y in zip(a[i], a[k])]
            k += 1
    return k


def product(A, B, n):
    cols = list(zip(*B))
    return [[sum(x*y for x, y in zip(row, col)) % n for col in cols]
            for row in A]


def verify(ell):
    reps = [(1, i) for i in range(ell)]+[(0, 1)]
    size, n = len(reps), ell**3
    identity = [[int(i == j) for j in range(size)] for i in range(size)]
    target = [[ell*c for c in row] for row in identity]
    # Teichmuller lift modulo ell^3.
    lift = [pow(i, ell**2, n) for i in range(ell)]
    assert all(pow(x, ell, n) == x for x in lift)
    direct = [[lift[(u*x+v*y) % ell] for u, v in reps] for x, y in reps]
    inverse = [[pow(c, -1, n) if c else 0 for c in row] for row in direct]
    assert product(inverse, direct, n) == target
    assert product(direct, inverse, n) == target
    assert rank_mod(inverse, ell) == ell-1
    assert rank_mod(direct, ell) == 2

    for j, matrix in ((1, inverse), (ell-2, direct)):
        polys = [[x**i*y**(j-i) % ell for i in range(j+1)] for x, y in reps]
        assert rank_mod(polys, ell) == j+1
        assert not any(any(row) for row in product(matrix, polys, ell))
        diffs = [[(pow(x-y, i, ell)-pow(x, i, ell))*pow(y, j-i, ell) % ell
                  for i in range(j+1)] for x, y in reps]
        assert rank_mod(diffs, ell) == j
        assert not any(diffs[0])

    # Complex conjugation diag(1,-1) acts by sign on either odd weight.
    action = []
    for x, y in reps:
        if x:
            index, sign = reps.index((x, -y % ell)), 1
        else:
            index, sign = size-1, -1
        action.append([sign*z for z in identity[index]])
    minus = [[x-y for x, y in zip(a, b)] for a, b in zip(action, identity)]
    assert size-rank_mod(minus, ell) == size//2
    for u in range(size//2+1):
        u_prime = size//2-u
        candidates = [theta for theta in range(-size, size+1)
                      if 1 <= u-theta and (ell-1)//2 <= u_prime+theta]
        assert candidates == [u-1]
    print(f"ell={ell}, incidence ranks {ell-1}, 2, unit rank {size//2}")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        verify(p)
