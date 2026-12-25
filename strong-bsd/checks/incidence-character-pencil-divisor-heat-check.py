#!/usr/bin/env python3
"""Exact conditional Euler factors and Selmer quotient model checks."""

from fractions import Fraction as Q
from itertools import product
from math import prod


def conditional_products():
    primes = (127, 131, 137)
    gammas = (Q(-13, 139), Q(-13, 143), Q(-7, 143))
    base = primes[0]**2 * primes[1] * primes[2]
    divs = [primes[0]**a * primes[1]**b * primes[2]**c
            for a, b, c in product(range(3), range(2), range(2))]
    for z in (1, 2):
        law = {d: Q(1, d**z) * prod(1-Q(1, p**z) for p in primes
                                    if (base//d) % p == 0) for d in divs}
        assert sum(law.values()) == 1
        for L in divs:
            post = {d: w*L**z for d, w in law.items() if d % L == 0}
            assert sum(post.values()) == 1

            def statistic(d, s):
                return prod(1+g/p**s for p, g in zip(primes, gammas)
                            if d % p == 0)

            first, second, joint = Q(1), Q(1), Q(1)
            for p, g in zip(primes, gammas):
                u = Q(1) if L % p == 0 else Q(1, p**z)
                first *= 1 + g*u/p
                second *= 1 + g*u/p**2
                joint *= (1 + g*u/p)*(1 + g*u/p**2) + g*g*u*(1-u)/p**3
            assert first == sum(w*statistic(d, 1) for d, w in post.items())
            assert second == sum(w*statistic(d, 2) for d, w in post.items())
            assert joint == sum(w*statistic(d, 1)*statistic(d, 2)
                                for d, w in post.items())
    print("Conditional first and mixed products on", 2*len(divs), "events")


def rank(rows):
    rows = [list(row) for row in rows]
    r = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        for i in range(r+1, len(rows)):
            ratio = rows[i][j] / rows[r][j]
            rows[i] = [u-ratio*v for u, v in zip(rows[i], rows[r])]
        r += 1
    return r


def matrix_check(m, d, x, omit):
    moduli = (m, m, d, x)
    elements = list(product(*(range(a) for a in moduli)))
    n = len(elements)
    k = m*m*d
    assert n == k*x

    def sub(a, b):
        return tuple((i-j) % q for i, j, q in zip(a, b, moduli))

    weights = {(0, 0, 0, 0): Q(1), (1, 0, 0, 0): Q(2, 3)}
    if not omit:
        weights[0, 1, 0, 0] = Q(1, 5)
    if d > 1:
        weights[0, 0, 1, 0] = Q(4, 7)
    total = sum(weights.values())
    diff = dict.fromkeys(elements, Q())
    for a, u in weights.items():
        for b, v in weights.items():
            diff[sub(b, a)] += u*v
    sampled = d*sum(diff.values()) / n
    assert sampled == total**2 / (m*m*x)
    M = [[diff[sub(v, u)]/total**2 for v in elements] for u in elements]
    assert all(sum(row) == 1 for row in M)
    assert all(M[i][j] == M[j][i] for i, j in product(range(n), repeat=2))
    mult = n - rank([[Q(i == j) - M[i][j] for j in range(n)] for i in range(n)])
    assert mult == x*(m if omit else 1)
    trace = sum(row[i] for i, row in enumerate(M))
    assert trace/x - 1 == k*sum((weights.get(a, Q())/total - Q(1, k))**2
                               for a in elements if a[3] == 0)
    print("m", m, "torsion factor", d, "quotient order", x,
          "missing generator", omit, "unit multiplicity", mult)


if __name__ == "__main__":
    conditional_products()
    for m, d in ((2, 2), (3, 1)):
        for omit in (False, True):
            matrix_check(m, d, 2, omit)
