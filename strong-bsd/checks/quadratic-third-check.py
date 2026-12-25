"""Finite arithmetic checks for quadratic-third-power.md. Python 3.10+.

These test group-ring interpolation, the ramified transposition pivot, and the
matrix identity (F). They do not verify the arithmetic or cohomological inputs.
"""
from functools import lru_cache
from itertools import product
from random import Random

RNG = Random(1716)
BITS = 7


def coefficients(values):
    """Integer subset inversion with the zeroth coordinate as the low bit."""
    out = list(values)
    for j in range(BITS):
        bit = 1 << j
        for mask in range(len(out)):
            if mask & bit:
                out[mask] -= out[mask ^ bit]
    return out


def bound(values, degree):
    for mask, c in enumerate(coefficients(values)):
        assert c % (1 << min(3, max(0, mask.bit_count()-degree))) == 0


def mult(a, b):
    bt = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) % 8
             for col in bt] for row in a]


def correction(a, b, sign=-1):
    """For J/2=A, map to J(1 + U J)^(-1)/2 mod 8, or its inverse."""
    ab = mult(a, b)
    aba = mult(ab, a)
    ababa = mult(ab, aba)
    return [[(x + sign*2*y + 4*z) % 8 for x, y, z in zip(*rows)]
            for rows in zip(a, aba, ababa)]


def det(a):
    @lru_cache(None)
    def sub(mask):
        if mask == 0:
            return 1
        row = len(a)-mask.bit_count()
        rem, sign, val = mask, 1, 0
        while rem:
            bit = rem & -rem
            col = bit.bit_length()-1
            val += sign*a[row][col]*sub(mask ^ bit)
            sign, rem = -sign, rem-bit
        return val % 8
    return sub((1 << len(a))-1)


def ramified_pivot():
    """R/2=F2[e]/e^2, inertial quotient and g=1+e."""
    def mul(a, b):
        return (a*(b & 1) ^ ((a << 1)*(b >> 1))) & 3

    def image(matrix, v):
        return tuple(mul(row[0], v[0]) ^ mul(row[1], v[1])
                     for row in matrix)

    nontrivial = 0
    for a, b, c, d in product(range(2), repeat=4):
        if (a*d-b*c) % 2 == 0 or a != d:
            continue
        m = ((3*a ^ 1, 3*b), (3*c, 3*d ^ 1))
        kernel = [x for x in product(range(4), repeat=2) if image(m, x) == (0, 0)]
        assert len(kernel) == 4
        free = any(1 in (x & 1, y & 1) for x, y in kernel)
        assert free == ((a, b, c, d) != (1, 0, 0, 1))
        nontrivial += free
    assert nontrivial == 3
    return nontrivial


def bit(label, t):
    return ((label & t).bit_count() + (label >> BITS)) & 1


def matrix_family(d):
    # A=2B is alternating over the sign group ring. Within a pair, the
    # varying bit is also its two diagonal corrections, giving 2x^2=2x.
    # Off these pairs B has integral group-ring entries. Thus D*A also
    # lies over the ring, and 1+(D+U)A is invertible there.
    labels = [RNG.randrange(1 << (BITS+1)) for _ in range(d//2)]
    pairs = [(i, j) for i in range(d) for j in range(i+1, d)]
    constants = {ij: RNG.randrange(8) for ij in pairs}
    signs = {ij: RNG.randrange(1 << (BITS+1)) for ij in pairs}
    strictly_upper = {ij: RNG.randrange(1 << (BITS+1)) for ij in pairs}
    samples, entries, before = [], [[] for _ in range(d*d)], []
    for t in range(1 << BITS):
        diagonal = [bit(labels[i//2], t) for i in range(d)]
        b, u, du = ([[0]*d for _ in range(d)] for _ in range(3))
        for i in range(d):
            du[i][i] = diagonal[i]
        for i, j in pairs:
            x = diagonal[i] if i//2 == j//2 else 2*bit(signs[i, j], t)
            b[i][j] = (constants[i, j]+x) % 8
            b[j][i] = -b[i][j] % 8
            u[i][j] = du[i][j] = 1-2*bit(strictly_upper[i, j], t)
        m = correction(b, du)
        m0 = correction(m, u, sign=1)
        for i in range(d):
            for j in range(d):
                assert (m0[i][j]-b[i][j]) % 2 == 0
                entries[i*d+j].append(m[i][j])
        raw = det(m0)
        adjust = sum(diagonal[i]*diagonal[j]*m0[i][j] for i, j in pairs)
        value = raw*(1+4*adjust) % 8
        assert value == det(b)
        assert value in (0, 1, 4)
        samples.append(value)
        before.append(raw)
    for col in entries:
        bound(col, 1)
    bound(samples, d)
    return len(samples), sum(x != y for x, y in zip(samples, before))


def bit_interpolation():
    # Products of linear bits and a lifted Pfaffian-type polynomial with
    # separately sampled monomials, including the XOR carry in degree two.
    ntests = 0
    for s, f in product(range(4), repeat=2):
        supports = [sum(1 << i for i in RNG.sample(range(BITS), f))
                    for _ in range(7)]
        labels = [RNG.randrange(1 << (BITS+1)) for _ in range(s)]
        vals = []
        for t in range(1 << BITS):
            factors = [int(t & k == k) for k in supports]
            pair_carry = sum(x*y for i, x in enumerate(factors) for y in factors[:i])
            lift = sum(factors)-2*pair_carry
            assert lift % 4 == sum(factors) % 2
            vals.append((lift % 4)*all(bit(k, t) for k in labels))
        for mask, c in enumerate(coefficients(vals)):
            assert c % (1 << min(2, max(0, mask.bit_count()-s-2*f))) == 0
        ntests += len(vals)
    return ntests


if __name__ == "__main__":
    assert __debug__, "Run with assertions enabled"
    print("Free transposition kernels", ramified_pivot())
    print("Bit interpolation samples", bit_interpolation())
    tests = [matrix_family(d) for d in (2, 4, 6) for _ in range(3)]
    changed = sum(ch for _, ch in tests)
    assert changed > 0
    print("Matrix evaluations", sum(n for n, _ in tests))
    print("Nontrivial diagonal corrections", changed)
