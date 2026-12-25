"""Finite identities used in incidence-character-even-inverse.md."""
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod

forms = ((1, 0), (0, 1), (-10, 9), (-17, 9))
dirs = ((0, 1), (1, 0), (9, 10), (9, 17))
corners = list(product((0, 1), repeat=4))


def rank(rows, p):
    pivots = {}
    for row in rows:
        row = [a % p for a in row]
        for i in range(len(row)):
            c = row[i]
            if not c:
                continue
            if i in pivots:
                row = [(a-c*b) % p for a, b in zip(row, pivots[i])]
            else:
                pivots[i] = [a*pow(c, -1, p) % p for a in row]
                break
    return len(pivots)


def check_prime(p):
    rows = {}
    for w in corners:
        rows[w] = [[dirs[j][c] if w[j] == t else 0
                    for j in range(4) for t in (0, 1)] for c in (0, 1)]
    for i, w in enumerate(corners):
        for w2 in corners[:i]:
            h = sum(a != b for a, b in zip(w, w2))
            assert rank(rows[w]+rows[w2], p) == (3 if h == 1 else 4)
    lifts = []
    for i, (a, b) in enumerate(forms):
        for w in corners:
            if not w[i]:
                row = [(a*x+b*y) % p for x, y in zip(*rows[w])]
                assert all(rank([row, r], p) == 2 for r in lifts)
                lifts.append(row)
    assert len(lifts) == 32
    total = 0
    fib = [[0]*p for _ in forms]
    for u, v in product(range(p), repeat=2):
        fs = [(a*u+b*v) % p for a, b in forms]
        k = pow(prod(fs), (p-1)//2, p)
        val = 0 if k == 0 else (1 if k == 1 else -1)
        total += val
        for i, t in enumerate(fs):
            fib[i][t] += val
    m = Q(total, (p-1)*(p-3))
    assert all(row == [0]+[m*(p-3)]*(p-1) for row in fib)
    return m


def all_bits(ps):
    for bits in product((0, 1), repeat=len(ps)):
        yield bits, prod(Q(1 if b else p-1, p) for b, p in zip(bits, ps))


def check_majorant(ps, z):
    masks = [s for s in product((0, 1), repeat=len(ps))
             if prod(p for b, p in zip(s, ps) if b) <= z]
    G = sum(prod(Q(1, p-1) for b, p in zip(s, ps) if b) for s in masks)
    weighted = {}
    for bits, prob in all_bits(ps):
        r = [Q(1-p*b, p-1) for p, b in zip(ps, bits)]
        w = sum(prod(v for b, v in zip(s, r) if b) for s in masks)**2/G
        weighted[bits] = w*prob
        if not any(bits):
            assert w == G
    assert sum(weighted.values()) == 1
    for fixed in product((None, 0, 1), repeat=len(ps)):
        mass = sum(w for bits, w in weighted.items()
                   if all(b is None or a == b for a, b in zip(bits, fixed)))
        pr = prod(Q(1 if b else p-1, p) for b, p in zip(fixed, ps) if b is not None)
        assert mass/pr <= 4**sum(b is not None for b in fixed)
    print("majorant masks", len(masks), "conditional tests", 3**len(ps))


def polynomial_check(ps, means):
    data = []
    for signs in product((-1, 1), repeat=len(ps)):
        centered = [s-means[p] for p, s in zip(ps, signs)]
        prob = prod((1+s*means[p])/2 for p, s in zip(ps, signs))
        coeff = [-means[p]*(p-3)/p for p in ps]
        t = sum(b*x for b, x in zip(coeff, centered))
        poly = sum((-t/2)**i/factorial(i) for i in range(9))**2
        data.append((centered, prob, poly))
    expansion = {}
    for m in product((0, 1), repeat=len(ps)):
        scale = prod(1-means[p]**2 for p, b in zip(ps, m) if b)
        expansion[m] = sum(prob*v*prod(x for x, b in zip(xs, m) if b)
                           for xs, prob, v in data)/scale
    for xs, _, val in data:
        assert val == sum(c*prod(x for x, b in zip(xs, m) if b)
                          for m, c in expansion.items())
    print("centered polynomial coefficients", len(expansion))


if __name__ == "__main__":
    primes = (11, 13, 19, 23, 29, 31, 37, 41, 43, 47)
    mu = {p: check_prime(p) for p in primes}
    print("all 32 forms and 120 corner pairs at", len(primes), "primes")
    check_majorant(primes[:5], 450)
    polynomial_check(primes[:4], mu)
