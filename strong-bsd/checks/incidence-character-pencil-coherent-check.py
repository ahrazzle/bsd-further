#!/usr/bin/env python3
"""Exact matrix and orbit checks plus illustrative coherent products."""
from itertools import product
from math import isqrt

I = (1, 0, 0, 1)


def mul(A, B, n):
    a, b, c, d = A
    e, f, g, h = B
    return tuple(z % n for z in (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))


def image(A, n):
    a, b, c, d = A
    return {(((a-1)*x+b*y) % n, (c*x+(d-1)*y) % n)
            for x, y in product(range(n), repeat=2)}


def mod8():
    ker = set()
    for A in product((0, 1), repeat=4):
        B = mul(A, A, 2)
        ker.add(tuple(x ^ y for x, y in zip(A, B)))
    span = {(0, 0, 0, 0)}
    for A in ker:
        span |= {tuple(x ^ y for x, y in zip(A, B)) for B in span}
    assert len(span) == 8 and all(A[0] == A[3] for A in span)
    print("trace-zero span", len(span))


def generators(n):
    gs = [(n-1, 0, 0, 1), (1, 0, 0, n-1), (5 % n, 0, 0, 1),
          (1, 0, 0, 5 % n), (1, 2, 0, 1), (1, 0, 2, 1)]
    todo = [I]
    seen = {I}
    for A in todo:
        for B in gs:
            M = mul(A, B, n)
            if M not in seen:
                seen.add(M)
                todo.append(M)
    assert len(seen) == (n//2)**4
    v = list(product((0, n//2), repeat=2))
    # Images of the six generators in E[2], after killing the central value.
    possible = [[z for z in v if z in image(g, n)] for g in gs]
    tests = [((0, 1), {(0, 0)})]
    for indices in [(0, 5), (1, 4), (2, 5, 5), (3, 4, 4)]:
        A = I
        for i in indices:
            A = mul(A, gs[i], n)
        tests.append((indices, image(A, n)))
    kept = []
    for Z in product(*possible):
        if all(tuple(sum(Z[i][j] for i in ids) % n for j in (0, 1)) in im
               for ids, im in tests):
            kept.append(Z)
    assert kept == [((0, 0),)*6]
    print(f"mod {n}, generated {len(seen)}, admissible adjusted tuples {len(kept)}")


def labels():
    # Bits for -1,2,5,7,17.
    basis = [(22, 7), (6, 15), (0, 1), (2, 3)]
    pairs = set()
    for mask in product((0, 1), repeat=4):
        u = v = 0
        for (x, y), b in zip(basis, mask):
            if b:
                u ^= x
                v ^= y
        pairs.add((u, v))
    assert len(pairs) == 16
    assert {(x, y) for x, y in pairs if len({x, y, 0}) == 2} == {(0, 1), (2, 2)}
    assert (0, 0) in pairs
    print("orbit counts 4,2,1 have multiplicities 1,2,13")
    return sorted(pairs)


def ap(p):
    syms = [-1]*p
    for j in range(1, (p+1)//2):
        syms[j*j % p] = 1
    syms[0] = 0
    return -sum(syms[x*(x-10)*(x-17) % p] for x in range(p))


def tests():
    for l, p in [(3, 11), (5, 3), (7, 19)]:
        assert pow(ap(p)**2-4*p, (l-1)//2, l) == l-1
    lab = labels()
    zvals = (.25, .5, .75)
    vals = [[1.]*len(lab) for _ in zvals]
    last = [1.]*len(zvals)
    for p in range(3, 5001):
        if p not in (5, 7, 17) and all(p % k for k in range(2, isqrt(p)+1)):
            bits = sum(1 << i for i, a in enumerate((-1, 2, 5, 7, 17))
                       if pow(a, (p-1)//2, p) != 1)
            a = ap(p)
            assert (p+1-a) % 4 == 0
            for z, vs in zip(zvals, vals):
                u = p**(-z)
                q = (u-1/p)/(1-a/p+(a/p-1/p)*u)
                assert 0 < q < 1
                if z <= .5:
                    assert q >= u/6
                for j, (x, y) in enumerate(lab):
                    if (x & bits).bit_count() % 2 or (y & bits).bit_count() % 2:
                        vs[j] *= (1-q*q)/(1+3*q*q)
        if p in (100, 1000, 5000):
            now = [sum(vs)/len(lab) for vs in vals]
            assert 1/16 <= now[0] < now[1] < now[2] < 1
            assert all(x <= y for x, y in zip(now, last))
            last = now
            print(f"X={p}", *(f"{v:.10f}" for v in now))


if __name__ == "__main__":
    mod8()
    for n in (4, 8, 16):
        generators(n)
    tests()
