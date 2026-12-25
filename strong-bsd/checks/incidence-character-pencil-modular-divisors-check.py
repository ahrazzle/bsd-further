#!/usr/bin/env python3
"""Finite checks of local mark counts and the completion multiplicities."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def check_separation():
    for orders, m in [((2, 2), 3), ((2, 6), 3), ((2, 8), 5), ((2, 9), 3)]:
        A = list(product(*(range(d) for d in orders)))
        n = prod(orders)
        counts = Counter()
        for subset in combinations(A, m):
            total = tuple(sum(x[j] for x in subset) % d
                          for j, d in enumerate(orders))
            counts[total] += factorial(m)
        for r in A:
            prob = Q(counts[r], n**(m-1))
            assert prob >= 1-Q(comb(m, 2), n) > 0
            for t in A:
                new = tuple((u+m*v) % d for u, v, d in zip(r, t, orders))
                assert counts[r] == counts[new]
        if orders == (2, 6):
            assert len(set(counts.values())) > 1
    print("Finite separation weights agree on translates by mA")


def check_mark(p, a):
    # Smooth projective model of E, using Z=1 and the residue disk at O.
    q = p**a
    points = [(x, y, 1) for x, y in product(range(q), repeat=2)
              if (y*y-x*(x-10)*(x-17)) % q == 0]
    points.extend((x, 1, z) for x, z in product(range(0, q, p), repeat=2)
                  if (z-x*(x-10*z)*(x-17*z)) % q == 0)
    assert len(points) == {3: 4, 11: 16}[p]*p**(a-1)
    incidences = [0]*len(points)
    sections = 0
    for A, B, C in product(range(q), repeat=3):
        if A % p or B % p or C % p:
            sections += 1
            for i, (x, y, z) in enumerate(points):
                incidences[i] += (A*x+B*y+C*z) % q == 0
    rho = (1-Q(1, p**2))/(q*(1-Q(1, p**3)))
    assert sections == q**3-(q//p)**3
    assert all(Q(n, sections) == rho for n in incidences)
    # An arbitrary bijection on marks suffices for this identity.
    coincidences = sum(n*m for n, m in zip(incidences, reversed(incidences)))
    assert Q(coincidences, sum(incidences)**2) == Q(1, len(points))
    print(f"Prime power {q}, marks {len(points)}, zero probability {rho}")


def check_total():
    # S3 acts by i -> sign*i+b on the indices, sign on F3 and trivially
    # on the four rational elements of the two-torsion.
    m = 3
    for a, h, torsion in product((1, 2), (1, 2), range(4)):
        solutions = 0
        for z in range(3):
            # (z, torsion) always solves the first equation of (16).
            F = [[(z+h*j-a*i) % 3 for j in range(3)] for i in range(3)]
            assert all(sum(F[i][j] for i, j in enumerate(perm)) % 3 == 0
                       for perm in permutations(range(3)))
            assert all((m-1)*((torsion >> bit) & 1) % 2 == 0 for bit in (0, 1))
            affine = all((sign*z-z-(h-a)*b) % 3 == 0
                         for sign, b in product((-1, 1), range(3)))
            full = all(F[(sign*i+b) % 3][(sign*j+b) % 3] == sign*F[i][j] % 3
                       for sign, b, i, j in product((-1, 1), range(3),
                                                     range(3), range(3)))
            assert affine == full
            solutions += affine
        assert solutions == (a == h)
    print("Affine three-point model verifies the displacement criterion")


def check_two_completions():
    # Integer lifts in the free lattice, with torsion written as two bits.
    for m in (3, 5):
        systems = list(product(range(m), repeat=2))
        weights = {(i, j, t): 50-i*i-j*j+t
                   for i, j, t in product(range(-5, 6), range(-4, 5), range(4))}
        classes = Counter()
        for (i, j, t), w in weights.items():
            classes[i % m, j % m] += w
        for x in (1, 4, 9):
            total = 0
            for (u, v), (r, s) in product(systems, repeat=2):
                # Each of x equal-torsor choices contributes this square.
                aligned = sum(w for (i, j, t), w in weights.items()
                              if (i-r+u) % m == (j-s+v) % m == 0)
                total += x*aligned**2
            assert Q(total, (x*m*m)**2) == Q(sum(v*v for v in classes.values()),
                                              x*m*m)
    print("Two-completion factors agree for all tested class counts")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    check_separation()
    for p, a in ((3, 1), (3, 2), (3, 3), (11, 1)):
        check_mark(p, a)
    check_total()
    check_two_completions()
