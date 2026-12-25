"""Exact finite group checks for torsor-frequency.md, independent of prime sampling."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def enumerate_nine():
    # Selmer model S = C9 + C9 + C3. A mask records actual rows, including zero.
    rows = list(product(range(9), repeat=2))

    def mask(predicate):
        return sum(1 << i for i, (u, v) in enumerate(rows) if predicate(u, v))

    primitive = mask(lambda u, v: gcd(u, v, 9) == 1)
    small = mask(lambda u, v: u < 3 and v < 3 and (u or v))
    fixed = Counter()
    for a, b, c, d in product(range(9), repeat=4):
        if (a * d - b * c) % 3:

            def fixed_mod(m, a=a, b=b, c=c, d=d):
                return mask(
                    lambda u, v: (
                        ((a - 1) * u + c * v) % m == 0
                        and (b * u + (d - 1) * v) % m == 0
                    )
                )

            fixed[fixed_mod(9), fixed_mod(3) & small] += 1
    assert sum(fixed.values()) == 3888

    # Each map S -> E[9] is determined by three columns. For S[3] the
    # generators are 3e1, 3e2, e3. Divide their images by 3 in E[9].
    def columns(order):
        scale = 9 // order
        result = Counter()
        for x, y in product(range(order), repeat=2):
            at_nine = mask(lambda u, v, x=x, y=y: scale * (u * x + v * y) % 9 == 0)
            at_three = mask(lambda u, v, x=x, y=y: (u * x + v * y) % 3 == 0)
            result[at_nine, at_three] += 1
        return result

    for order in (9, 9, 3):
        merged = Counter()
        for (x, y), count in columns(order).items():
            for (a, b), mult in fixed.items():
                merged[a & x, b & y] += count * mult
        fixed = merged

    total = sum(fixed.values())
    assert total == 3888 * (9 * 9 * 3) ** 2
    moments = Counter()
    hits = 0
    marked = Counter()
    for (a, b), mult in fixed.items():
        g = (a & primitive).bit_count()
        z = {1: 1, 3: 27 * b.bit_count(), 9: 243 * g}
        hits += mult * (g > 0)
        for m, n in product(z, repeat=2):
            moments[m, n] += mult * z[m] * z[n]
        for e in (1, 3, 9):
            torsion = mask(lambda u, v, e=e: e * u % 9 == e * v % 9 == 0)
            marked[e] += mult * g * (a & torsion).bit_count()
    sizes = {1: 1, 3: 27, 9: 243}
    phi = {1: 1, 3: 2, 9: 6}
    for (m, n), value in moments.items():
        assert Fraction(value, total) == sum(
            phi[t] * s for t, s in sizes.items() if m % t == n % t == 0
        )
    for e, value in marked.items():
        assert Fraction(value, total) == sum(
            Fraction(e // t * sizes[9 // t], 243**2) for t in sizes if e % t == 0
        )
    observed = Fraction(81 * 6 * hits, total)
    assert observed == model(3, [1, 3, 3])
    print(total, "weighted cases, scaled frequency", observed)


def model(q, x):
    a = len(x) - 1
    deficit = Fraction(q**3, q**2 - 1) + sum(
        q ** (1 + 5 * k) * x[k] for k in range(1, a)
    )
    return (1 - deficit / (q ** (5 * a) * x[a])) / x[a]


def decode(q, a, f):
    assert f > 0
    x = 1
    while x * f < Fraction(9, 10):
        x *= q
    assert x * f <= Fraction(11, 10)
    encoded = round((q ** (5 * a) * x * (1 - x * f) - Fraction(q**3, q**2 - 1)) / q)
    assert encoded >= 0
    result = [1]
    pos = 0
    while encoded:
        encoded, digit = divmod(encoded, q)
        if digit:
            assert digit == 1 and pos >= 5 * len(result)
            result.append(q ** (pos - 5 * len(result)))
        pos += 1
    assert len(result) == a
    return result + [x]


def check_decode():
    assert model(3, [1, 1]) == Fraction(71, 72)
    assert model(3, [1, 3, 9]) != model(3, [1, 9, 9])
    tested = 0
    for q, a in product((3, 5, 7), range(1, 6)):
        for counts in product((0, 1, 6), repeat=a):
            x = [
                q ** sum(min(j, k) * c for j, c in enumerate(counts, 1))
                for k in range(a + 1)
            ]
            error = Fraction(q, 4 * q ** (5 * a) * x[-1] ** 2)
            for sign in (-1, 1):
                assert decode(q, a, model(q, x) + sign * error) == x
                tested += 1
    print(tested, "perturbed decodings")


enumerate_nine()
check_decode()
