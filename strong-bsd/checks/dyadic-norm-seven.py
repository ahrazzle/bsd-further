"""Local pairing and Frobenius checks for a family of quadratic twists at 389."""

from collections import Counter
from math import isqrt, prod

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def g(x):
    return 4 * x**3 + 4 * x * x - 8 * x + 1


def quartic(t):
    return (t * t - 4) ** 2 + 128 - 32 * t


def legendre(v, p):
    a = pow(v, (p - 1) // 2, p)
    assert a in (1, p - 1)
    return 1 if a == 1 else -1


def two_part(v):
    k = (v & -v).bit_length() - 1
    return k, v >> k


def two_symbol(d, v):
    e, u = two_part(v)
    return (-1) ** (((u - 1) // 2) * ((d - 1) // 2) + e * ((d * d - 1) // 8))


def check_at_two():
    for d, t in [(1, 0), (3, 14), (5, 10), (7, 6)]:
        e, u = two_part(quartic(t))
        assert e % 2 == 0 and u % 8 == d
        s = two_symbol(d, t - 2)
        assert s == (-1 if d in (3, 5) else 1)
        print("d mod 8, t, valuation, odd residue, local sign:", d, t, e, u % 8, s)


# Low-to-high order polynomials over F_p.  Extract all linear factors
# by gcd with x^p-x without constructing a splitting field.
def remainder(a, b, p):
    a = a[:]
    x = pow(b[-1], -1, p)
    while a and len(a) >= len(b):
        c = a[-1] * x % p
        start = len(a) - len(b)
        for j, z in enumerate(b):
            a[start + j] = (a[start + j] - c * z) % p
        while a and not a[-1]:
            a.pop()
    return a


def linear_part(poly, p):
    f = [t % p for t in poly]
    a = [1]
    for bit in bin(p)[2:]:
        z = [0] * (2 * len(a) - 1)
        for j, x in enumerate(a):
            for k, y in enumerate(a):
                z[j + k] = (z[j + k] + x * y) % p
        a = remainder(([0] if bit == "1" else []) + z, f, p)
    a += [0] * max(0, 2 - len(a))
    a[1] = (a[1] - 1) % p
    while a and not a[-1]:
        a.pop()
    while a:
        f, a = a, remainder(f, a, p)
    inv = pow(f[-1], -1, p)
    return [(x * inv) % p for x in f]


def main():
    a, b, c = -8, -32, 144
    disc = (
        256 * c**3
        - 128 * a * a * c * c
        + 144 * a * b * b * c
        - 27 * b**4
        + 16 * a**4 * c
        - 4 * a**3 * b * b
    )
    assert disc == 2**20 * 389
    assert quartic(2) == 64
    check_at_two()
    p = 331
    roots = [t for t in range(p) if quartic(t) % p == 0]
    signs = [legendre(2 * (t - 2), p) for t in roots]
    assert roots == [36, 182, 185, 259] and signs == [1, -1, -1, 1]
    print("split quartic at 331", roots, signs)
    data = {}
    counts = Counter()
    for p in range(3, 10001, 2):
        if p == 389 or any(p % q == 0 for q in range(2, isqrt(p) + 1)):
            continue
        A = linear_part([1, -8, 4, 4], p)
        B = linear_part([144, -32, -8, 0, 1], p)
        assert (len(A), len(B)) in [(1, 2), (2, 1), (2, 3), (4, 1), (4, 5)]
        if p < 500:
            assert len(A) - 1 == sum(g(t) % p == 0 for t in range(p))
            assert len(B) - 1 == sum(quartic(t) % p == 0 for t in range(p))
        if len(A) == 1:
            r = -B[0] % p
            assert quartic(r) % p == 0 and legendre(389, p) == 1
            sign = legendre(2 * (r - 2), p)
            assert sign == two_symbol(p, {1: -2, 3: 12, 5: 8, 7: 4}[p % 8]) * legendre(
                r - 2, p
            )
            data[p] = (r, sign)
            counts[p % 8, sign] += 1
    assert data[7] == (1, -1)
    assert data[67] == (47, 1)
    assert [p for p, (t, s) in data.items() if p <= 59 and s < 0] == [
        5,
        7,
        13,
        19,
        41,
        59,
    ]
    for factors, expected in [([5, 7], 1), ([5, 7, 13], -1), ([5, 67], -1)]:
        assert prod(data[p][1] for p in factors) == expected
    print("eligible primes through 10000", len(data))
    print("residue, sign, count", sorted((i, s, n) for (i, s), n in counts.items()))


if __name__ == "__main__":
    main()
