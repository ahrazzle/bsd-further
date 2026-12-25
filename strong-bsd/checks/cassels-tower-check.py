"""Finite group checks for cassels-tower.md."""
from collections import Counter
from itertools import product
from random import Random

rng = Random(204901)


def parity(x):
    return x.bit_count() & 1


def span(gens):
    space = {0}
    for g in gens:
        space.update([v ^ g for v in space])
    return space


def random_basis(n):
    b = [1 << i for i in range(n)]
    for _ in range(6 * n):
        i, j = rng.sample(range(n), 2)
        b[i] ^= b[j]
    return b


def dim(space):
    assert len(space).bit_count() == 1
    return len(space).bit_length() - 1


def orth(space, against, pair):
    return {x for x in space if not any(pair(x, y) for y in against)}


def swap(x):
    return ((x & 0x5555) << 1) | ((x & 0xaaaa) >> 1)


def test(a, U, counts):
    # P has adjacent symplectic pairs of order 2^a. Work in the group with
    # each exponent raised by one. Quotient the annihilator of T by T,
    # where T is U embedded in its two-torsion. This defines L directly.
    m = len(a)
    top = max(a)
    power = [1 << k for k in a]
    low = range(m)
    reps = {min(x ^ u for u in U) for x in range(1 << m)}
    red = [min(x ^ u for u in U) for x in range(1 << m)]
    rho = lambda x: (0, red[x])
    D, V, H, C, W, K, form = {}, {}, {}, {}, {}, {}, {}
    W[0] = {}
    for j in range(1, top + 3):
        mask = sum(1 << i for i in low if a[i] == j)
        bj = lambda x, y, mask=mask: parity(swap(x) & y & mask)
        D[j] = span(1 << i for i in low if a[i] >= j)
        V[j] = D[j] & U
        H[j] = orth(D[j], V[j], bj)
        C[j] = V[j] & H[j]
        form[j] = bj

    elements = {}
    for u, v in product(U, reps):
        # Coordinates of an element x with 2x in T, modulo T.
        x = tuple(((u >> i & 1) + 2 * (v >> i & 1)) * (power[i] // 2)
                  for i in low)
        elements[u, v] = x

    def divide(x, h):
        # Solve h*z=x+t with z orthogonal to T, varying t in T.
        # The lift of a zero coordinate can have free parity when its
        # cyclic order divides h. Enumerate those choices exactly.
        for t in U:
            y = [(x[i] + power[i] * (t >> i & 1)) % (2 * power[i])
                 for i in low]
            if any(v % h for v in y):
                continue
            for z in product(*[(0, 1) if h >= 2 * power[i] else (y[i] // h,)
                               for i in low]):
                bits = sum((z[i] & 1) << i for i in low)
                if all(not parity(swap(bits) & u) for u in U):
                    return z
        return None

    for j in range(1, top + 2):
        h = 1 << (j - 1)
        W[j] = {w: z for w, x in elements.items()
                if (z := divide(x, h)) is not None}
        K[j] = {w for w in W[j] if w[0] == 0}
        assert {w[0] for w in W[j]} == C[j]
        if j == 1:
            assert dim(W[j]) == m - 2 * dim(U) + dim(V[j]) + dim(C[j])
            assert K[j] == {rho(x) for x in D[1]}
        else:
            assert dim(W[j]) == (dim(D[j-1]) - dim(V[j-1]) - dim(C[j-1])
                                 + dim(V[j]) + dim(C[j]))
            assert K[j] == {rho(x) for x in H[j-1]}

        def pair(x, y):
            z, b = W[j][x], elements[y]
            numerator = sum((z[i] * b[i+1] - z[i+1] * b[i]) << (top - a[i])
                            for i in range(0, m, 2))
            assert not numerator % (1 << top)
            return (numerator >> top) & 1

        if j > 1:
            for x, y in product(H[j-1], repeat=2):
                assert pair(rho(x), rho(y)) == form[j-1](x, y)
                counts['kernel pairs'] += 1
        for x, y in product(D[j], W[j]):
            assert pair(rho(x), y) == form[j](x, y[0])
            counts['cross pairs'] += 1
        perp = orth(W[j], K[j], pair)
        assert {x[0] for x in perp} == V[j+1]
        assert perp & K[j] == {rho(x) for x in D[j]}
        for x, y in product(perp, repeat=2):
            value = pair(x, y)
            assert value == form[j+1](x[0], y[0])
            counts['quotient pairs'] += 1
            counts['nonzero quotient pairs'] += value
        counts['layers'] += 1
    counts['groups'] += 1


def local_sum(n, counts):
    # Random maximal totally singular Z in a hyperbolic quadratic space.
    # Use elementary isometries and coordinate swaps to mix the two sides.
    basis = [(1 << i, 0) for i in range(n)]
    for _ in range(12 * n):
        i, j = rng.sample(range(n), 2)
        if rng.randrange(2):
            basis = [(x ^ ((x >> i & 1) << j), y ^ ((y >> j & 1) << i))
                     for x, y in basis]
        else:
            basis = [(x ^ ((x ^ y) & (1 << i)), y ^ ((x ^ y) & (1 << i)))
                     for x, y in basis]
    Z = span(x | (y << n) for x, y in basis)
    mask = (1 << n) - 1
    projection = lambda x, y: parity((x >> n) & y & mask)
    assert all(not projection(x, x) for x in Z)
    radical = orth(Z, Z, projection)
    assert radical == {x for x in Z if x & mask in Z}
    assert (n - dim(radical)) % 2 == 0
    counts['local triples'] += 1


if __name__ == '__main__':
    counts = Counter()
    for n in (2, 4, 6, 8):
        for _ in range(40):
            local_sum(n, counts)
    for m1, m2, runs in [(2, 2, 100), (2, 4, 48), (4, 4, 12)]:
        for i in range(runs):
            exps = [rng.randint(1, 5) for _ in range((m1 + m2) // 2)]
            a = [x for x in exps for _ in range(2)]
            b, c = random_basis(m1), random_basis(m2)
            k = i % (min(m1, m2) + 1)
            U = span(b[j] | (c[j] << m1) for j in range(k))
            test(a, U, counts)
    assert counts['nonzero quotient pairs']
    print(dict(counts))
