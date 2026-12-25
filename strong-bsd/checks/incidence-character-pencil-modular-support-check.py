#!/usr/bin/env python3
"""Two-adic table bounds and direct simultaneous finite-field tests."""

from fractions import Fraction as Q
from itertools import combinations, product


def determinant_table(q=16):
    table = []
    parities = ((1, 0), (0, 1), (1, 1))
    for a, b, c in product(range(2), repeat=3):
        row = []
        for i, j in parities:
            if a == c == 0:
                target = Q(1, 3) if b*j else Q(1, 6) if b else Q(5, 42)
            else:
                target = Q(1) if (a*b*j + c*(a*(i+j)+b*j)) % 2 else Q(1, 3)
            # Conditional average of |det(h,V)|_2. When det=0 mod q its
            # contribution is in [0,1/q]. Test three depths of the coefficients.
            for k in range(3):
                required = (a+b+2**k*b*j) % 2
                h0 = range(a, q, 2) if c else range(a+2*required, q, 4)
                v0 = (a*(i+j)+b*j) % 2
                cases, exact, unknown = 0, 0, 0
                for x, y, u, v in product(h0, range(c, q, 2),
                                           range(v0, q, 2), range(b*j, q, 2)):
                    det = (x*v-y*u) % q
                    cases += 1
                    if det:
                        exact += q//(det & -det)
                    else:
                        unknown += 1
                assert Q(exact, cases*q) <= target <= Q(exact+unknown, cases*q)
            row.append(target)
        table.append(row)
    totals = tuple(sum(col)/64 for col in zip(*table))
    assert totals == (Q(19, 336), Q(215, 2688), Q(53, 896))
    print("All 72 finite determinant bounds passed. Densities", totals)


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


def simultaneous(p, q):
    A, B = (1, 12), (8, 12)
    moves = [(add_mod(p, R, R), add_mod(q, R, R)) for R in (A, B)]
    todo, orbit = [(None, None)], {(None, None)}
    while todo:
        a, b = todo.pop()
        for u, v in moves:
            x = (add_mod(p, a, u), add_mod(q, b, v))
            if x not in orbit:
                todo.append(x)
                orbit.add(x)
    return ((10, 0), (10, 0)) in orbit


def coefficient_classes(p):
    counts = [0]*p
    for i in range(p):
        counts[i*i % p] += 1
    N = 1+sum(counts[x*(x-10)*(x-17) % p] for x in range(p))
    q = N & -N
    odd = N//q

    def multiples(R):
        step = None
        for _ in range(2*odd):
            step = add_mod(p, step, R)
        items = [None]
        for _ in range(q-1):
            items.append(add_mod(p, items[-1], step))
        assert add_mod(p, items[-1], step) is None
        return items

    A, B = multiples((1, 12)), multiples((8, 12))
    solutions = {(i, j) for i, j in product(range(q), repeat=2)
                 if add_mod(p, A[i], B[j]) == (10, 0)}
    return q, solutions


def compare():
    selected = (37, 43, 53, 67, 71, 151)
    data = {p: coefficient_classes(p) for p in selected}
    for p in selected:
        assert data[p][1]
    assert {j % 2 for i, j in data[37][1]} == {1}
    assert {j % 2 for i, j in data[43][1]} == {0}
    forbidden = []
    for p, q in combinations(selected, 2):
        m = min(data[p][0], data[q][0])
        left = {(i % m, j % m) for i, j in data[p][1]}
        right = {(i % m, j % m) for i, j in data[q][1]}
        assert bool(left & right) == simultaneous(p, q)
        if not (left & right):
            forbidden.append((p, q))
    assert (37, 43) in forbidden
    print("Incompatible pairs among 15 direct product-group tests", forbidden)


if __name__ == "__main__":
    determinant_table()
    compare()
