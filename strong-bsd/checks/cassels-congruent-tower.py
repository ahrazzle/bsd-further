"""Exact finite checks for cassels-congruent-tower.md."""
from itertools import combinations, product
from math import prod, isqrt

FIRST = [3, 11, 19, 43]
SECOND = [59, 683, 227, 1931, 307, 547]
PRIMES = FIRST + SECOND
N1, N2 = prod(FIRST), prod(SECOND)


def bit(a, p):
    v = pow(a, (p-1)//2, p)
    assert v in (1, p-1)
    return int(v != 1)


def span(rows):
    s = {0}
    for x in rows:
        s.update([y ^ x for y in s])
    return s


def dot(row, x):
    return (row & x).bit_count() % 2


def matvec(rows, x):
    return sum(dot(row, x) << i for i, row in enumerate(rows))


def kernel(rows, size):
    # Binary row echelon form, largest set bit first.
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()-1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    basis = []
    for j in range(size):
        if j in pivots:
            continue
        v = 1 << j
        for i, row in sorted(pivots.items()):
            v |= dot(row, v) << i
        assert all(not dot(r, v) for r in rows)
        basis.append(v)
    return span(basis)


def parameters():
    assert len(set(PRIMES)) == len(PRIMES)
    for p in PRIMES:
        assert p % 8 == 3 and all(p % i for i in range(2, isqrt(p)+1))
    for i in range(0, len(PRIMES), 2):
        p, q = PRIMES[i:i+2]
        for r in PRIMES[:i]:
            assert bit(p, r) == bit(q, r)
            assert bit(r, p) == bit(r, q)
    assert all(not bit(N1, q) for q in SECOND)
    print('block products', N1, N2)


def pair_matrices():
    tested = 0
    pairs = list(zip(PRIMES[::2], PRIMES[1::2]))
    for k in range(len(pairs)+1):
        for subset in combinations(pairs, k):
            ps = sum((list(p) for p in subset), [])
            A = []
            for i, p in enumerate(ps):
                r = sum(bit(q, p) << j for j, q in enumerate(ps) if j != i)
                A.append(r | ((r.bit_count() % 2) << i))
            P = span(3 << i for i in range(0, 2*k, 2))
            assert all(matvec(A, x) in P for x in P)
            for x in range(1 << (2*k)):
                y = matvec(A, x)
                assert ((x ^ y ^ matvec(A, y)) in P) == (x in P)
                assert (x ^ y ^ matvec(A, y)) != 0 or not x
                tested += 1
    print('pair-subset vectors', tested)


# Coordinates for squareclasses are indexed by -1, 2 and all ten primes.
BASIS = [-1, 2] + PRIMES
L = len(BASIS)
MASK = (1 << L)-1
ORD1 = ((1 << len(FIRST))-1) << 2
ORD2 = MASK ^ (ORD1 | 3)
KERNEL = span([ORD1, ORD1 << L])


def local_two(a):
    v = (abs(a) & -abs(a)).bit_length()-1
    return (2*(v % 2)) | {1: 0, 7: 1, 5: 4, 3: 5}[(a >> v) % 8]


def ground(twist, relax, basis=BASIS):
    length = len(basis)
    d = prod(twist)
    assert d % 8 in (1, 5)
    # Enumerate the rational binary conditions for E_twist, allowing full
    # localization at 'relax'. Each prime outside these supports is good.
    equations = [1 | (1 << length)]  # same sign
    pos = [i for i, p in enumerate(basis) if p in twist]
    for i in range(2, length):
        if i not in pos and basis[i] not in relax:
            equations.extend([1 << i, 1 << (i+length)])
    for i in pos:
        p = basis[i]
        other = prod(twist)//p
        row = sum(bit(x, p) << j for j, x in enumerate(basis) if i != j)
        # Kummer values (-1,-d) and (d,2), using each actual unit part.
        equations.extend([row ^ (bit(other, p) << i) ^ (bit(-1, p) << (i+length)),
                          (row << length) ^ (bit(-other, p) << (i+length)) ^ (bit(2, p) << i)])
    local = span([1 | (local_two(-d) << 3), local_two(d) | (2 << 3), 4 << 3])
    ann = [v for v in range(64) if all(not dot(v, x) for x in local)]
    for v in ann:
        equations.append(sum(dot(v, local_two(x) << (3*j)) << (i + j*length)
                             for j in (0, 1) for i, x in enumerate(basis)))
    return kernel(equations, 2*length)


def restrict(z):
    return min(z ^ k for k in KERNEL)


def check_example():
    for twist in [[], FIRST, SECOND, PRIMES]:
        p = prod(twist)
        v = ground(twist, [])
        a = sum(1 << i for i, q in enumerate(BASIS) if q in twist)
        assert v == span([1 | ((1 | a) << L), a | (2 << L)])
        print('rational twist', p, 'two-Selmer order', len(v))

    old = ground([], FIRST)
    new = ground(SECOND, FIRST)
    assert old & new == KERNEL
    # Filter the first rational relaxed group at all places of block two.
    left = old.copy()
    sizes = []
    for p in SECOND[::2]:
        row = sum(bit(q, p) << j for j, q in enumerate([-1, 2]+FIRST))
        left = {z for z in left if not dot(row, z) and not dot(row, z >> L)}
        sizes.append(len(left))
    assert left == KERNEL
    print('surviving rational representatives', sizes)
    W = {restrict(z) for z in old}
    V = {restrict(z) for z in new}
    assert len(W) == len(V) == 64 and W & V == {0}
    print('restricted relaxed groups', len(W), len(V), 'intersection', len(W & V))
    # The following are predictions under the quadratic count, not a
    # separate 4-descent on the biquadratic field.
    s = [0, 0, 0, 0, 0]
    for i, block in enumerate([FIRST, SECOND], start=1):
        s = [0] + [(1 << i)*len(block) - 4 + 2*x for x in s[:-1]]
    assert s == [0, 20, 28, 28, 28]
    print('predicted log2 Sha counts', s)


if __name__ == '__main__':
    parameters()
    pair_matrices()
    check_example()
