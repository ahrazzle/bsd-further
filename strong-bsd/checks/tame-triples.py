"""Finite binary descent and recurrence for tame-triples.md. Python 3.10+."""
from math import isqrt, prod

BASIS = (-1, 2, 5, 7, 17)
OLD = (0, 2, 5, 7, 17)
POINTS = ((170, -10), (10, -70), (1, -1), (2, -2))
PRIMES = (179, 257, 83, 1019, 2393, 7523, 36299, 29137, 79987)
CODES = (11, 12, 7)
WITHIN = ((0, 1, 0), (1, 0, 1), (1, 1, 0))
ACROSS = ((0, 0, 0), (0, 1, 0), (0, 0, 1))


def leg(a, p):
    v = pow(a, (p - 1) // 2, p)
    assert v in (1, p - 1)
    return int(v != 1)


def local(a, p):
    if not p:
        return int(a < 0)
    v = 0
    while a % p == 0:
        a //= p
        v ^= 2
    return v | ({1: 0, 7: 1, 5: 4, 3: 5}[a % 8] if p == 2 else leg(a, p))


def dot(x, y):
    return (x & y).bit_count() % 2


def matvec(rows, x):
    return sum(dot(r, x) << i for i, r in enumerate(rows))


def rank(rows):
    pivots = {}
    for r in rows:
        while r:
            i = r.bit_length() - 1
            if i not in pivots:
                pivots[i] = r
                break
            r ^= pivots[i]
    return len(pivots)


def equations(primes, old_only=False):
    """Pack two squareclass bits per generator, first coordinate first."""
    basis = BASIS + primes
    d = prod(primes)
    rows = []
    for p in OLD if old_only else OLD + primes:
        if p in OLD:
            assert local(d, p) == 0
            points = POINTS
        else:
            points = ((170, -10 * d), (10 * d, -70))
        values = [local(a, p) | (local(b, p) << 3) for a, b in points]
        assert rank(values) == (1 if p == 0 else 3 if p == 2 else 2)
        for h in range(1, 64):
            if any(dot(h, x) for x in values):
                continue
            row = sum(dot(h, local(q, p) << (3 * j)) << (2 * i + j)
                      for i, q in enumerate(basis) for j in (0, 1))
            if rank(rows + [row]) > len(rows):
                rows.append(row)
    return rows


def check_examples():
    for i, q in enumerate(PRIMES):
        assert all(q % f for f in range(2, isqrt(q) + 1))
        assert sum(leg(x, q) << j for j, x in enumerate(BASIS)) == CODES[i % 3]
        for j, r in enumerate(PRIMES):
            if i == j:
                continue
            a, b = i % 3, j % 3
            if i // 3 == j // 3:
                assert leg(r, q) == WITHIN[a][b]
            elif i < j:
                assert leg(r, q) == ACROSS[a][b]
    assert len(equations(())) == 6
    for mask in range(1, 8):
        primes = tuple(q for i, q in enumerate(PRIMES) if mask >> (i // 3) & 1)
        assert 10 + 2 * len(primes) - len(equations(primes)) == 2
    print('Direct local ranks pass for all seven nonempty subproducts.')


def transition_data():
    L, M = [], []
    for i, c in enumerate(CODES):
        for j in (0, 1):
            L.append(sum(((c >> h) & 1) << (2 * h + j) for h in range(5)))
            # Bits of (10,170) and (-70,-10) on the five old generators.
            a, b = ((6, 22), (15, 7))[j]
            r = (dot(c, a) | (dot(c, b) << 1)) << (2 * i)
            for h in range(3):
                if WITHIN[i][h]:
                    r ^= (1 << (2 * i + j)) ^ (1 << (2 * h + j))
            M.append(r)
    assert L == [69, 138, 80, 160, 21, 42]
    assert M == [6, 11, 29, 42, 5, 58]
    return L, M


def check_period(parity, period):
    L, M = transition_data()
    R = [v ^ ((1 << i) if parity and i >= 2 else 0) for i, v in enumerate(M)]
    P = [17, 34, 0, 0, 17, 34]
    old = equations(PRIMES[:3], old_only=True)
    assert old == [1, 17473, 12, 52272, 62428, 48, 64, 20881, 416, 512]
    allowed = [(z & 1023, z >> 10) for z in range(1 << 16) if not matvec(old, z)]
    assert len(allowed) == 64
    fibers = [[] for _ in range(64)]
    for v in range(64):
        fibers[matvec(R, v)].append(v)
    states = [{0: 1} for pair in allowed]
    counts = []
    for step in range(1, period + 2):
        future = []
        for (x, s), row in zip(allowed, states):
            const = matvec(L, x) ^ (s & 60)
            target = {}
            for t, count in row.items():
                for v in fibers[const ^ matvec(P, t)]:
                    target[t ^ v] = target.get(t ^ v, 0) + count
            future.append(target)
        states = future
        if step == 1:
            first = states
        total = sum(row.get(s, 0) for (_, s), row in zip(allowed, states))
        if step % 2 == parity:
            assert total == 4
        counts.append(total)
    assert states == first
    print('parity', parity, 'period', period, 'totals', counts)


if __name__ == '__main__':
    check_examples()
    check_period(0, 2)
    check_period(1, 4)
