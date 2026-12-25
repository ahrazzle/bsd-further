"""Outward-rounded arithmetic for the four rational twists of E389.

All interval endpoints are integers divided by 2**128.  Requires only the
Python standard library. No L-function, elliptic curve or interval package.
"""

from fractions import Fraction
from math import factorial, gcd, isqrt

if not __debug__:
    raise RuntimeError("run with assertions enabled")

S = 1 << 128


def ceil_div(a, b):
    return -((-a) // b)


class I:
    def __init__(self, a, b=None):
        if b is None:
            assert isinstance(a, int)
            a = b = a * S
        assert a <= b
        self.l, self.h = a, b

    def __neg__(self):
        return I(-self.h, -self.l)

    def __add__(self, x):
        x = interval(x)
        return I(self.l + x.l, self.h + x.h)

    __radd__ = __add__

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        x = interval(x)
        u = [a * b for a in (self.l, self.h) for b in (x.l, x.h)]
        return I(min(u) // S, ceil_div(max(u), S))

    __rmul__ = __mul__

    def __truediv__(self, x):
        x = interval(x)
        assert x.l > 0
        u = [(a * S, b) for a in (self.l, self.h) for b in (x.l, x.h)]
        return I(min(a // b for a, b in u), max(ceil_div(a, b) for a, b in u))

    def __rtruediv__(self, x):
        return interval(x) / self

    def sqrt(self):
        return I(isqrt(self.l * S), isqrt(self.h * S) + 1)

    def inside(self, a, b, den=1):
        assert a * S < den * self.l <= den * self.h < b * S, (a, b, den, self)

    def __repr__(self):
        return f"[{self.l*10**7//S},{ceil_div(self.h*10**7,S)}]/10^7"


def interval(x):
    return x if isinstance(x, I) else I(x)


def atan_inv(q):
    a = sum(Fraction((-1) ** j, (2 * j + 1) * q ** (2 * j + 1)) for j in range(64))
    b = a + Fraction(1, 129 * q**129)
    return I(int(S * a), int(S * b) + 1)


PI = 16 * atan_inv(5) - 4 * atan_inv(239)


def log_short(x):
    assert S <= x.l <= x.h <= 2 * S
    z = (x - 1) / (x + 1)
    u = z
    w = I(0)
    for j in range(48):
        w += u / (2 * j + 1)
        u *= z * z
    assert 3 * S < 97 * 3**97
    return 2 * w + I(0, 1)


LOG2 = log_short(I(2))


def log_pos(x):
    assert S <= x.l
    k = x.l.bit_length() - S.bit_length()
    if x.h > (2 * S << k):
        # A very short interval straddling a power of two.
        assert x.h <= (4 * S << k)
        return I(log_pos(I(x.l, x.l)).l, log_pos(I(x.h, x.h)).h)
    return k * LOG2 + log_short(x / (1 << k))


def root(lo, hi):
    def g(t):
        return 4 * t**3 + 4 * S * t * t - 8 * S * S * t + S**3

    assert g(lo) * g(hi) < 0
    while hi - lo > 1:
        m = (lo + hi) // 2
        if g(lo) * g(m) < 0:
            hi = m
        else:
            lo = m
    assert g(lo) * g(hi) < 0
    return I(lo, hi)


def period(a, b):
    x, y = a.sqrt(), b.sqrt()
    for _ in range(7):
        x, y = (x + y) / 2, (x * y).sqrt()
    assert 0 <= x.h - y.l < 10**5
    return PI / I(y.l, x.h)


def height(a, b):
    for _ in range(5):
        a, b = (
            a**4 + 4 * a * a * b * b - 2 * a * b**3 + 3 * b**4,
            4 * a**3 * b + 4 * a * a * b * b - 8 * a * b**3 + b**4,
        )
        assert gcd(a, b) == 1
    x = log_pos(I(max(abs(a), abs(b))))
    return (x + I(0, (log_pos(I(17)) / 3).h)) / (4**5)


def traces(nmax):
    """Prime counts and Euler recursion, including the bad factor."""
    a = [0] * (nmax + 1)
    a[1] = 1
    for p in range(2, nmax + 1):
        if any(p % q == 0 for q in range(2, isqrt(p) + 1)):
            continue
        if p == 2:
            ap = -2
        else:
            squares = {x * x % p for x in range(p)}
            ap = 0
            for x in range(p):
                v = (4 * x**3 + 4 * x * x - 8 * x + 1) % p
                if v:
                    ap += -1 if v in squares else 1
        if p == 389:
            assert ap == 1
        else:
            assert ap * ap <= 4 * p
        for j in range(1, nmax // p + 1):
            a[j * p] = ap * a[j] - (p * a[j // p] if p != 389 and j % p == 0 else 0)
    assert all(abs(a[n]) <= 2 * n for n in range(1, nmax + 1))
    return a


def chi(D, n):
    if n % 2 == 0:
        return 0
    m = 1 if n % 4 == 1 else -1
    u = 1 if n % 8 in (1, 7) else -1
    if D == 28:
        return m * (0 if n % 7 == 0 else (1 if n % 7 in (1, 2, 4) else -1))
    return {-4: m, 8: u, -8: m * u}[D]


def small_exp(t):
    assert 0 < t.l <= t.h < S // 10 and S < 10**33 * factorial(33)
    x = u = I(1)
    for j in range(1, 33):
        u = (-u * t) / j
        x += u
    return x + I(-1, 0)


def series(t):
    assert 0 <= t.l <= t.h <= 16 * S
    y, u = I(0), I(1)
    for j in range(1, 129):
        u = (-u * t) / j
        y += u / j
    assert 16**129 * S < factorial(129) * 129
    return y + I(-1, 0)


AT16 = series(I(16))


def folded(D, a):
    z = (2 * PI) / (abs(D) * I(389).sqrt())
    z.inside(11, 80, 1000)
    sign = chi(D, -389)
    assert sign == (1 if D in (-8, 28) else -1)
    q = small_exp(z)
    q.inside(0, 99, 100)
    nmax = ((24 if sign == 1 else 16) * S) // z.h
    assert nmax < len(a) and nmax < 2200
    w = I(0)
    power = I(1)
    for n in range(1, nmax + 1):
        power *= q
        b = a[n] * chi(D, n)
        if b == 0:
            continue
        if sign == 1:
            kernel = power
        else:
            # Integral from n*z to 16 with the missing positive
            # integral from 16 to infinity bounded separately.
            kernel = log_pos(16 / (n * z)) + AT16 - series(n * z)
            kernel += I(0, ceil_div(S, 10**8))
        w += 2 * b * kernel / n
    # Tail bounded directly from the next interval for exp(-n*z).
    first = z * (nmax + 1)
    assert first.l >= 15 * S
    if sign == 1:
        tail = 4 * power * q / (1 - q)
    else:
        tail = 4 * power * q / ((1 - q) * first)
    return w + I(-tail.h, tail.h)


def rational_checks():
    def g(x):
        return 4 * x**3 + 4 * x * x - 8 * x + 1

    def add(P, R):
        x, y = P
        u, v = R
        if x == u:
            assert v == y and y
            m = (12 * x * x + 8 * x - 8) / (2 * y)
        else:
            m = (v - y) / (u - x)
        a = m * m / 4 - 1 - x - u
        b = m * (x - a) - y
        assert b * b == g(a)
        return a, b

    for n, t in [(0, Fraction(-9462, 7003)), (1, Fraction(-45026, 184729))]:
        P = Fraction(n), Fraction(1)
        assert g(P[0]) == P[1] ** 2
        R = add(P, P)
        x, w = add(add(R, R), P)
        assert -2 * x / (w - 1) == t and t.numerator % 4 == 2 and t.denominator % 2
    assert g(Fraction(1, 8)) == Fraction(9, 128)
    assert g(Fraction(-13, 4)) == Fraction(-(33**2), 16)
    for x in (0, 1, -1, 2, -2, Fraction(1, 2), Fraction(-1, 2)):
        for b in (2, -1):
            v = Fraction(g(x)) / b
            assert (
                v < 0
                or isqrt(v.numerator * v.denominator) ** 2
                != v.numerator * v.denominator
            )


def main():
    rational_checks()
    assert sum(Fraction(16**j, factorial(j)) for j in range(41)) * 16 > 10**8
    e1, e2, e3 = root(S // 2, S), root(0, S // 2), root(-3 * S, -2 * S)
    wp, wm = period(e1 - e3, e1 - e2), period(e1 - e3, e2 - e3)
    wp.inside(2490, 2491, 1000)
    wm.inside(1971, 1972, 1000)
    hp, hz = height(1, 8), height(-13, 4)
    hp.inside(2342, 2344, 1000)
    hz.inside(2706, 2708, 1000)
    print("period lengths", wp, wm)
    print("full abscissa heights", hp, hz)
    a = traces(2200)
    assert a[1:12] == [1, -2, -2, 2, -3, 4, -5, 0, 1, 6, -4]
    values = {}
    for D, lo in [(-8, 2788), (28, 3764), (8, 8250), (-4, 5337)]:
        values[D] = folded(D, a)
        values[D].inside(lo, lo + 1, 1000)
        print("discriminant", D, "leading term", values[D])
    for D, w, k in [(-8, wm, 4), (28, wp, 8)]:
        u = I(abs(D)).sqrt() * values[D] / w
        u.inside(2 * k - 1, 2 * k + 1, 2)
        print("integral period coordinate", D, u)
    for D, h, omega in [(8, hp, I(2).sqrt() * wp), (-4, hz, wm)]:
        u = values[D] / (omega * h)
        u.inside(99, 101, 100)
        print("square of trace index divided by four", D, u)
    # Coefficient valuations at the last dyadic Tate step.
    for d in (-1, 7):
        a2, a3, a4, a6 = 4 * d, 8, -32 * d * d, 16 * (d**3 - 1)
        assert a2 % 4 == a3 % 8 == a4 % 16 == 0 and a6 % 64 == 32
    assert not any((4 * x**3 + 4 * x * x - 8 * x + 1) % 7 == 0 for x in range(7))
    assert 389 % 7 == 4 and 389 % 4 == 1 and 389 % 8 == 5


if __name__ == "__main__":
    main()
