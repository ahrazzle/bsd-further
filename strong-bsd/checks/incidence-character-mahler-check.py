#!/usr/bin/env python3
"""Exact rational pencil and duplicate-height checks on y^2 = x(x-10)(x-17)."""
from functools import cache
from fractions import Fraction as Fr
from itertools import product
from math import gcd, lcm, isqrt, prod


def add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u:
        if y == -v:
            return None
        m = (3*x*x - 54*x + 170)/(2*y)
    else:
        m = (y-v)/(x-u)
    z = m*m + 27 - x - u
    return z, m*(x-z) - y


def point(x, y):
    assert y*y == x*(x-10)*(x-17)
    return (Fr(x), Fr(y))


def neg(P):
    return P if P is None else (P[0], -P[1])


GEN = tuple(point(*xy) for xy in ((1, 12), (8, 12), (0, 0), (10, 0)))

def F(P):
    x, y, z = P
    return x*(x-10*z)*(x-17*z)-y*y*z


def dot(P, Q):
    return sum(a*b for a, b in zip(P, Q))


def cross(P, Q):
    x, y, z = P
    a, b, c = Q
    return y*c-z*b, z*a-x*c, x*b-y*a


def normalize(P):
    d = gcd(*P)
    sgn = 1 if next(x for x in P if x) > 0 else -1
    return tuple(sgn*x//d for x in P)


def projective(P):
    if P is None:
        return (0, 1, 0)
    x, y = P
    d = lcm(x.denominator, y.denominator)
    return normalize((int(d*x), int(d*y), d))


BAD = (2, 5, 7, 17)


def multiply(k, P):
    if k < 0:
        return multiply(-k, neg(P))
    if k == 0:
        return None
    return add(P, multiply(k - 1, P))


def combination(coefficients):
    P = None
    for a, g in zip(coefficients, GEN):
        P = add(P, multiply(a, g))
    return P


def clear_bad(a):
    if a == 0:
        return 0
    for p in BAD:
        while a % p == 0:
            a //= p
    return a


def dup_content(P):
    if P is None:
        return 1
    a, b = P[0].as_integer_ratio()
    return gcd((a*a-170*b*b)**2, 4*a*b*(a-10*b)*(a-17*b))


@cache
def correction(P):
    # Sample the integral input to d_p at P and 2P.
    d = dup_content(P)
    assert clear_bad(d) == 1
    assert isqrt(d)**2 == d and (2*5*7*17) % isqrt(d) == 0
    assert dup_content(add(P, P)) == 1
    return isqrt(d)


def denominator(P):
    return 1 if P is None else isqrt(P[0].denominator)


def line(P, U):
    V = neg(add(P, U))
    a, b, c = vectors = list(map(projective, (P, U, V)))
    if P != U:
        m = normalize(cross(a, b))
    else:
        x, y, z = a
        m = normalize((3*x*x-54*x*z+170*z*z, -2*y*z,
                       -27*x*x+340*x*z-y*y))
    assert all(F(u) == dot(m, u) == 0 for u in vectors)
    leading = next(x for x in (m[1], m[0], m[2]) if x)
    assert abs(leading) == prod(denominator(t) for t in (P, U, V))
    return m, prod(correction(t) for t in (P, U, V))


def coordinates(a, b, c):
    d = cross(a, b)
    i = next(i for i, n in enumerate(d) if n)
    return Fr(cross(c, b)[i], d[i]), Fr(cross(a, c)[i], d[i])


def bezout(a, b):
    if b == 0:
        return abs(a), 1 if a >= 0 else -1, 0
    old, new = (a, 1, 0), (b, 0, 1)
    while new[0]:
        q = old[0]//new[0]
        old, new = new, tuple(x-q*y for x, y in zip(old, new))
    if old[0] < 0:
        return tuple(-x for x in old)
    return old


def lattice(a, b, ratio):
    # Dual of the pulled back lattice in the initial two-line basis.
    # Its row lattice has basis (1,t), (0,d), t reduced modulo d.
    d = gcd(*cross(a, b))*abs(ratio)
    first, t = 0, Fr(0)
    for x, y in zip(a, b):
        first, u, v = bezout(first, x)
        t = u*t + ratio*v*y
    assert first == 1 and d > 0
    t %= d
    assert all(((ratio*y-t*x)/d).denominator == 1 for x, y in zip(a, b))
    return d, t


def test_pencil(P0, shifts):
    initial = []
    seen = set()
    for U in (None, *GEN, *map(neg, GEN), add(GEN[0], GEN[1]),
              add(GEN[0], neg(GEN[1])), add(GEN[0], GEN[0])):
        m, weight = line(P0, U)
        if m not in seen:
            initial.append((m, weight, U))
            seen.add(m)
    assert len(initial) >= 4
    a, b, c = (t[0] for t in initial[:3])
    x0, y0 = coordinates(a, b, c)
    D0, t0 = lattice(a, b, Fr(1))
    shapes = {}
    checked = 0
    for vector, Q in shifts:
        P = add(P0, add(Q, Q))
        images = [line(P, add(U, neg(Q))) for _, _, U in initial]
        a1, b1, c1 = (t[0] for t in images[:3])
        x1, y1 = coordinates(a1, b1, c1)
        ratio = (x0/y0)*(y1/x1)
        D, t = lattice(a1, b1, ratio)
        assert clear_bad((D/D0).numerator) == clear_bad((D/D0).denominator) == 1
        assert clear_bad(((t-t0)/D0).denominator) == 1
        # The first line is the reference with residual pair O, -P0.
        assert initial[0][2] is None
        J = [p for p in BAD if correction(P0) % p and correction(Q) % p == 0]
        assert D/D0 == prod(J) and ((t-t0)/D0).denominator == 1
        assert images[0][1] == initial[0][1] * prod(J)**2
        for p in J:
            S = GEN[3] if p == 7 else GEN[2]
            u, v = coordinates(a, b, line(P0, S)[0])
            assert ((u+t*v)/p).denominator == (D*v/p).denominator == 1
        shape = (D, t, images[0][1])
        key = tuple(u % 2 for u in vector)
        assert shapes.setdefault(key, shape) == shape
        for (m, w, U), (n, v) in zip(initial, images):
            x, y = coordinates(a, b, m)
            X, Y = coordinates(a1, b1, n)
            scale = x/X if X else y*ratio/Y
            assert (x, y*ratio) == (scale*X, scale*Y)
            assert abs(scale) == prod(p for p in J if correction(U) % p == 0)
            # The common height shift cancels after dividing by its
            # reference value. Compare fourth powers of the exact scales.
            assert scale**4 * v * initial[0][1] == w * images[0][1]
            checked += 1
    return checked, len({s[:2] for s in shapes.values()}), len(set(shapes.values()))


if __name__ == "__main__":
    representatives = [combination(v) for v in product(range(2), repeat=4)]
    shifts = [(v, combination(v)) for v in product(range(-2, 3), range(-2, 3),
                                                   range(2), range(2))]
    assert len(set(representatives)) == 16 and len(set(t for _, t in shifts)) == 100
    signatures = [tuple(int(correction(P) % p == 0) for p in BAD) for P in representatives]
    assert all(s[1] == s[2] ^ s[3] for s in signatures)
    assert len(set(signatures)) == 8
    masks = [tuple(u | v for u, v in zip(a, b)) for a, b in product(signatures, repeat=2)]
    for i in range(4):
        assert sum(x[i] for x in masks) == 192
        for j in range(i):
            assert sum(x[i]*x[j] for x in masks) == 144
    results = [test_pencil(P0, shifts) for P0 in representatives]
    assert sum(b for a, b, c in results) == 60
    print("pencils, translations, sections", len(results), len(shifts), sum(a for a, b, c in results))
    print("distinct lattice counts per pencil", [b for a, b, c in results])
    print("distinct joint counts per pencil", [c for a, b, c in results])
    print("distinct points checked through duplication", correction.cache_info().currsize)
