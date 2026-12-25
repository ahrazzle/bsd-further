"""Explicit locally soluble quartics over the real fourth-root field.

Uses rational arithmetic and the Python standard library.
"""

from fractions import Fraction as Q
from math import lcm

if not __debug__:
    raise RuntimeError("run with assertions enabled")


class F:
    """Q[r] with r^4 = 2, in the power basis."""

    def __init__(self, *v):
        self.u = tuple(map(Q, v)) + (Q(0),) * (4 - len(v))
        assert len(self.u) == 4

    def __eq__(self, b):
        return self.u == field(b).u

    def __add__(self, b):
        return F(*(x + y for x, y in zip(self.u, field(b).u)))

    __radd__ = __add__

    def __neg__(self):
        return F(*(-x for x in self.u))

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        z = [Q(0)] * 7
        for i, x in enumerate(self.u):
            for j, y in enumerate(field(b).u):
                z[i + j] += x * y
        for i in range(3):
            z[i] += 2 * z[i + 4]
        return F(*z[:4])

    __rmul__ = __mul__

    def __pow__(self, n):
        assert n >= 0
        a = F(1)
        for _ in range(n):
            a *= self
        return a

    def adjugate(self):
        a, b, c, d = self.u
        z = F(a, -b, c, -d)
        x, y, w, t = (z * self).u
        assert y == t == 0
        return z * F(x, 0, -w), x * x - 2 * w * w

    def norm(self):
        return self.adjugate()[1]

    def __truediv__(self, b):
        u, n = field(b).adjugate()
        return self * u * (Q(1) / n)

    def charpoly(self):
        # Newton sums, in descending coefficient order.
        a = [Q(1)]
        for n in range(1, 5):
            a.append(-sum(a[n - j] * 4 * (self**j).u[0] for j in range(1, n + 1)) / n)
        assert a[4] == self.norm()
        assert sum(v * self ** (4 - i) for i, v in enumerate(a)) == 0
        return a


def field(x):
    return x if isinstance(x, F) else F(x)


r = F(0, 1)


def g(u):
    return 4 * u**3 + 4 * u * u - 8 * u + 1


def point(u, v):
    assert v * v == g(u)
    return field(u), field(v)


def add(P, Q0):
    u, v = P
    a, b = Q0
    if u == a:
        assert v == b and v != 0
        m = (12 * u * u + 8 * u - 8) / (2 * v)
    else:
        m = (v - b) / (u - a)
    z = m * m / 4 - 1 - u - a
    return point(z, m * (u - z) - v)


def W(t):
    return point(7 + 5 * t, -55 - 38 * t)


def R(t):
    return point(t**3 + 2 * t**2 + t + 2, 6 * t**3 + 10 * t**2 + 8 * t + 11)


def real_signs(a):
    lo, hi = Q(1189207, 10**6), Q(1189208, 10**6)
    assert lo**4 < 2 < hi**4
    result = []
    for sign in (1, -1):
        lower = upper = 0
        for k, v in enumerate(field(a).u):
            v *= sign**k
            lower += min(v * lo**k, v * hi**k)
            upper += max(v * lo**k, v * hi**k)
        assert lower > 0 or upper < 0
        result.append(1 if lower > 0 else -1)
    return tuple(result)


def odd_residue(a):
    z = Q(a)
    n, d = z.numerator, z.denominator
    assert n
    return (n // (n & -n)) * (d // (d & -d)) % 4


def order2(a):
    # Each nonzero term has distinct valuation modulo four.
    vals = []
    for j, z in enumerate(field(a).u):
        if z:
            n, d = z.numerator, z.denominator
            vals.append(j + 4 * ((n & -n).bit_length() - (d & -d).bit_length()))
    return min(vals, default=10**6)


def irreducible(p, d, coeff):
    # A factor of degree <= 2 would divide x^(p^2)-x over F_p.
    assert p > 2 and all(p % i for i in range(2, p)) and pow(d, 4, p) == 2
    f = [sum(int(v) * d**j for j, v in enumerate(z.u)) % p for z in coeff]
    assert len(f) == 5 and f[-1] == 1

    def rem(a, b):
        a = a[:]
        while a and len(a) >= len(b):
            k = len(a) - len(b)
            t = a[-1] * pow(b[-1], -1, p) % p
            for j, x in enumerate(b):
                a[k + j] = (a[k + j] - t * x) % p
            while a and not a[-1]:
                a.pop()
        return a

    def mul(a, b):
        z = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                z[i + j] = (z[i + j] + x * y) % p
        return rem(z, f)

    a = [1]
    for bit in bin(p * p)[2:]:
        a = mul(a, a)
        if bit == "1":
            a = mul(a, [0, 1])
    a += [0] * max(0, 2 - len(a))
    a[1] = (a[1] - 1) % p
    while a and a[-1] == 0:
        a.pop()
    while a:
        f, a = a, rem(f, a)
    return len(f) == 1


def check(P, Q0, t, e, h, denom, expected, polynomial, sign, residue, place):
    u, v = P

    def f(y):
        return 16 * (12 * u * u + 8 * u - 8 + 2 * y * v) - (12 * u + 4 - y * y) ** 2

    # Coefficients of -f and the discriminant of the depressed quartic.
    a, b, c = -2 * (12 * u + 4), -32 * v, -f(0)
    disc = (
        256 * c**3
        - 128 * a * a * c * c
        + 144 * a * b * b * c
        - 27 * b**4
        + 16 * a**4 * c
        - 4 * a**3 * b * b
    )
    assert disc == 2**20 * 389
    coeff = [c, b, a, F(0), F(1)]
    assert all(z.denominator == 1 for w in coeff for z in w.u)
    witness = next(
        (p, d)
        for p in range(3, 500)
        if all(p % j for j in range(2, p))
        for d in range(p)
        if pow(d, 4, p) == 2 and irreducible(p, d, coeff)
    )
    assert real_signs(f(2)) == (1, 1)
    value = f(t)
    assert order2(value) == 2 * e and order2(h) == 0
    assert order2(value / r ** (2 * e) - h * h) >= 9

    T = (v + Q0[1]) / (Q0[0] - u)
    z = 8 * Q0[0] + 4 * u + 4 - T * T
    assert z != 0 and f(T) == -z * z
    signs = real_signs(2 - T)
    assert signs == (sign, sign)
    assert witness == (23, place)
    assert [denom * v for v in T.charpoly()] == polynomial
    assert lcm(*(v.denominator for v in T.charpoly())) == denom
    local_norm = (t - T).norm()
    assert local_norm == expected
    actual = odd_residue(local_norm)
    assert actual == residue != denom % 4
    print(
        "irreducible at",
        witness,
        "signs",
        signs,
        "dyadic norm",
        local_norm,
        "odd part",
        actual,
        "forced by odd primes",
        denom % 4,
    )


def main():
    p1, p2 = point(0, 1), point(1, 1)
    w, b = W(r * r), R(r)
    s = point(5 * r**3 - 7 * r + 1, -32 * r**3 - 30 * r**2 + 46 * r + 43)
    twice = add(p1, p1)
    assert add(w, W(-r * r)) == add(add(twice, p1), p2)
    assert add(b, R(-r)) == p2
    assert add(s, add(twice, p2)) == add(w, b)
    print("Two trace identities and the norm adjustment verified.")
    check(
        w,
        b,
        2 * r**3 + 2 * r**2,
        10,
        1 + r**3,
        7,
        Q(13248, 7),
        [7, -192, 1920, -8448, 14464],
        -1,
        1,
        8,
    )
    check(b, w, 2, 9, 1 + r**3, 7, Q(40688, 7), [7, 192, 1920, 8448, 14464], 1, 1, 15)
    check(s, w, 0, 9, 1, 73, Q(335344, 73), [73, 312, -4936, 19680, 335344], 1, 3, 15)


if __name__ == "__main__":
    main()
