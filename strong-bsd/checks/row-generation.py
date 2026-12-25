"""Check the finite inequalities in row-generation.md. Pipe in row-generation.gp."""

import sys
from ast import literal_eval
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil, comb, factorial, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def shift(poly, a):
    """Coefficients in increasing powers of X-a."""
    return [
        sum(comb(j, i) * poly[j] * a ** (j - i) for j in range(i, len(poly)))
        for i in range(len(poly))
    ]


def polynomial():
    # Row-reduce the ten odd Laguerre polynomials on the ten constraints.
    rows = []
    for k in range(1, 20, 2):
        poly = [F((-1) ** j * comb(k + 11, k - j), factorial(j)) for j in range(k + 1)]
        row = [poly[0], shift(poly, 28)[0]]
        for root in (38, 52, 68, 87):
            row.extend(shift(poly, root)[:2])
        rows.append(row + poly + [0] * (19 - k))
    for i in range(10):
        pivot = [a / rows[i][i] for a in rows[i]]
        for j, row in enumerate(rows):
            rows[j] = pivot if j == i else [a - row[i] * b for a, b in zip(row, pivot)]
    f = rows[0][10:]
    assert f[0] == 1
    # Check the transform directly in the monomial basis.
    for k in range(20):
        image = sum(
            f[j] * (-1) ** k * 2 ** (j - k) * factorial(j) * comb(j + 11, j - k)
            for j in range(k, 20)
        ) / factorial(k)
        assert image == -f[k]
    quotient = f
    for root in [28] + 2 * [38, 52, 68, 87]:
        terms = [quotient[-1]]
        for a in quotient[-2:0:-1]:
            terms.append(a + root * terms[-1])
        assert quotient[0] + root * terms[-1] == 0
        quotient = terms[::-1]
    assert min(shift(quotient, 28)) > 0
    return f


def bernstein(poly):
    """Degree 20 on a half-unit interval, with local coordinate X-a."""
    return [
        sum(c * F(comb(j, i), comb(20, i) * 2**i) for i, c in enumerate(poly[: j + 1]))
        for j in range(21)
    ]


def hinges(f):
    height = slope = 0
    for half in range(55, 27, -1):
        a = F(half, 2)
        base = sum((a / 2) ** k / factorial(k) for k in range(51))
        exp = [base / (2**k * factorial(k)) for k in range(20)]
        # Bernstein coefficients of f + (height + z*(1/2-X+a))*exp.
        const = [b + height * r for b, r in zip(bernstein(shift(f, a)), bernstein(exp))]
        coeff = [r / 2 - t for r, t in zip(bernstein(exp), bernstein([0] + exp))]
        assert min(coeff[:-1]) > 0 and coeff[-1] == 0 and const[-1] >= 0
        z = max([slope] + [-const[i] / coeff[i] for i in range(20)])
        z = F(ceil(z * 10**12), 10**12)
        assert all(c + z * r >= 0 for c, r in zip(const, coeff))
        yield 50 * (half + 1), z - slope  # knot in hundredths
        height += z / 2
        slope = z


def collisions(n, m):
    a, b = divmod(n, m)
    return m * a * (a - 1) // 2 + a * b


@cache
def lo(j):
    return (j**1024).bit_length() - 1


def hi(j):
    return lo(j) + 1


def log_bound(n, primes):
    """Upper bound for 1024 log2(min(1,C))."""
    if n == 1:
        return 0
    p = 70 if n < 10 else 30 if n < 400 else 10 if n < 800 else 1
    t = n + p - 1
    real = sum(j * hi(j) + (p + j - 1) * hi(p + j - 1) for j in range(1, n + 1))
    complex_part = n * hi(n) + sum(j * hi(j) for j in range(p, p + 2 * n, 2))
    local = 0
    for (prime, e, degree), count in primes.items():
        q = prime**degree
        if q > 2 * n:
            continue
        if prime == 2:
            layers = 2 * sum(collisions(n, (q - 1) * q**i) for i in range(e))
        else:
            layers = sum(collisions(n, (q - 1) * q**i // 2) for i in range(6))
        local += count * layers * lo(q)
    return min(0, F(2 * real + 10 * complex_part - local, n * t) - 12 * lo(t))


# A knot k in hundredths works if (125k/314159)^12 T C <= d.
# Use the largest certified k below 3300. Index 0 is the fallback.
thresholds = [12 * (hi(125 * k) - lo(314159)) for k in range(1, 3300)]


def check(T):
    assert (F(28 * 12500, 314159)) ** 12 < 4 and 4 * T <= 4000
    mass = 0
    for d, count in enumerate(groups):
        if not count:
            continue
        bounds = [bisect_right(thresholds, lo(d) - hi(T) - r) for r in logs]
        assert bounds[0] >= 1400 and bounds[-1] > 2800
        for knot, weight in weights:
            if knot > bounds[0] and weight:
                cap = max((m - 1) * max(0, knot - y) for m, y in zip(sizes[1:], bounds))
                mass += 2 * count * weight * cap / 100
    cutoff = isqrt(2**48 * 5**39 * 7**16 * 17**16) // (T * 6**12)
    print(T, cutoff, mass)
    return mass


inventory = literal_eval(sys.stdin.read())
primes = Counter(map(tuple, inventory))
groups = [0, 1] + [0] * 3999
for prime, e, degree in inventory:
    q = prime**degree
    for d in range(q, 4001, q):
        groups[d] += groups[d // q]
assert (sum(groups), sum(bool(c) for c in groups)) == (2589, 431)
sizes = [1]
while sizes[-1] < 29000:
    sizes.append(sizes[-1] + max(1, sizes[-1] // 25))
logs = [log_bound(n, primes) for n in sizes]
weights = list(hinges(polynomial()))
assert check(950) == F(49744084139567, 50000000000000)
assert check(955) == F(49998188143753, 50000000000000) < 1
assert check(956) > 1
assert check(1000) > 1
