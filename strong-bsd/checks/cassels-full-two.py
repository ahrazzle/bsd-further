"""Binary local checks for cassels-full-two.md."""
from itertools import product
from math import prod, isqrt
from pathlib import Path
from runpy import run_path

shared = run_path(str(Path(__file__).with_name('cassels-congruent-tower.py')))
bit, span, dot, kernel, local_two = [shared[n] for n in
    ('bit', 'span', 'dot', 'kernel', 'local_two')]
blocks = [(3, 227), (73, 97), (31, 2791)]
T = [(170, -10), (10, -70)]
G = T + [(1, -9), (8, -2)]
S = [0, 2, 5, 7, 17]


def loc(n, p):
    if not p:
        return int(n < 0)
    if p == 2:
        return local_two(n)
    r = 0
    while n % p == 0:
        r ^= 2
        n //= p
    return r | bit(n, p)


def pair(v, p):
    return loc(v[0], p) | (loc(v[1], p) << 3)


def full(allowed, p):
    ans = span(pair(v, p) for v in allowed)
    assert len(ans) == (2 if not p else 8 if p == 2 else 4)
    return ans


def packed(bits, basis):
    return prod(p for i, p in enumerate(basis) if (bits >> i) & 1)


def solve(basis, twist, relax=()):
    # All possible primes in the squareclasses are explicitly included.
    L = len(basis)
    d = prod(twist)
    rows = []
    for p in S + basis[5:]:
        if p in relax:
            continue
        if p in S:
            assert not loc(d, p)
            good = full(G, p)
        elif p in twist:
            good = full([(170, -10*d), (10*d, -70)], p)
        else:
            good = span([1, 8])
        for v in range(1, 64):
            if any(dot(v, u) for u in good):
                continue
            rows.append(sum(dot(v, loc(q, p) << (3*j)) << (i + j*L)
                            for i, q in enumerate(basis) for j in (0, 1)))
    return kernel(rows, 2*L)


def unpack(z, basis):
    return packed(z, basis), packed(z >> len(basis), basis)


def verify():
    for x, y in [(1, 12), (8, 12)]:
        assert x*(x-10)*(x-17) == y*y
    basis = [-1, 2, 5, 7, 17]
    original = solve(basis, ())
    assert len(original) == 16
    assert len({v for v in G}) == 4
    vec = {unpack(z, basis): z for z in original}
    assert len(span(vec[x] for x in [*T, (1,-1), (2,-2)])) == 16
    assert len(span([1, 2|4, 8, 16])) == 16  # -1, 10, 7, 17
    print('original dimension', 4)
    old = []
    survivors = original
    for p, q in blocks:
        for r in (p, q):
            assert all(r % i for i in range(2, isqrt(r)+1))
            assert not bit(prod(old), r)
            assert len(span(pair(v, r) for v in T)) == 4
        assert all(not loc(p*q, r) for r in S + old)
        assert all(bit(r, p) == bit(r, q) for r in old)
        survivors = {z for z in survivors if not pair(unpack(z, basis), p)}
        print('pair', p, q, 'survivors', len(survivors))
        old.extend([p, q])
        if survivors != {0}:
            continue
        big = basis + old
        rational = solve(big, ())
        twisted = solve(big, old)
        relaxed = solve(big, (), old)
        assert len(rational) == len(twisted) == 16
        assert rational & twisted == {0} and len(relaxed) == 4**len(old)
        print('twist', prod(old), 'orders', len(rational), len(twisted), len(relaxed))
        # Project off the new ramification to recover the two point classes.
        for v in [(1, -1), (2, -2)]:
            lifts = [z for z in twisted if (z & 31, (z >> len(big)) & 31) ==
                     (vec[v] & 31, vec[v] >> 5)]
            assert len(lifts) == 1
            print('  lift of', v, 'is', unpack(lifts[0], big))


if __name__ == '__main__':
    verify()
