"""Finite checks for the rational series in marked-59-poisson.md.

Only the Python standard library is needed.  The point sums use small
rectangles in the two given rational generators.  These checks concern
finite arithmetic. The limit arguments use modularity and analysis.
"""
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt


P = (1, 12)
Q = (8, 12)
TORSION = (None, (0, 0), (10, 0), (17, 0))
BAD = (2, 5, 7, 17)


def chi(a, q):
    r = pow(a % q, (q - 1)//2, q)
    return -1 if r == q - 1 else r


def plus(p, r, q=0):
    if p is None:
        return r
    if r is None:
        return p
    x, y = p
    u, v = r
    if x == u:
        if y != v or not y:
            return None
        a, b = 3*x*x - 54*x + 170, 2*y
    else:
        a, b = y-v, x-u
    t = (a*pow(b, -1, q)) % q if q else F(a)/b
    X = t*t + 27 - x - u
    Y = t*(x-X) - y
    if q:
        return X % q, Y % q
    assert Y*Y == X*(X-10)*(X-17)
    return X, Y


def multiples(p, n, q=0):
    if q:
        p = (p[0] % q, p[1] % q)
    out = [None]
    for _ in range(n-1):
        out.append(plus(out[-1], p, q))
    return out


def data(p):
    if p is None:
        return 1, F(0), 1, 0, 1
    x, y = map(F, p)
    A, C = x.numerator, x.denominator
    B = isqrt(C)
    assert C == B*B and gcd(A, C) == 1
    b = 1
    for q in BAD:
        if B % q and (2*y.numerator) % q == 0:
            if (3*A*A - 54*A*C + 170*C*C) % q == 0:
                b *= q
    h, r = divmod((A-10*C)**2 + 70*C*C, b)
    assert r == 0 and h > 0
    w = 10*abs(y)/((x-5)**2+25) if x <= 10 else 2*abs(y)/((x-17)**2+1)
    return h, w, A, B, b


def char_value(p, j, q):
    z = 1 if p is None else (p[0]-10)**2 + 70
    return chi(z*(2 if j % 2 else 1), q)


def character_table(q, m, n):
    rows = multiples(P, m+1, q)
    cols = multiples(Q, n+1, q)
    assert n % 2 == 0 and rows[-1] is None and cols[-1] is None
    table = [[char_value(plus(x, y, q), j, q)
              for j, y in enumerate(cols[:-1])] for x in rows[:-1]]
    counts = Counter(z for row in table for z in row)
    mean = F(counts[1]-counts[-1], m*n)
    print("character", q, "counts", sorted(counts.items()), "mean", mean)
    return table, mean


def rational_rows(tables):
    rows, cols = multiples(P, 5), multiples(Q, 5)
    points = []
    for i, x in enumerate(rows):
        for j, y in enumerate(cols):
            p = plus(x, y)
            h, _, _, _, b = data(p)
            assert b == 2**(j % 2)
            for q, table in tables.items():
                assert chi(h, q) == table[i % len(table)][j % len(table[0])]
            for t in TORSION:
                r = plus(p, t)
                hh, w, A, B, b = data(r)
                assert hh == h and w >= 0 and hh % 3 == 1
                _, _, _, Bs, bs = data(plus(r, (10, 0)))
                assert hh == 70*(F(B**4, b)+F(Bs**4, bs))
                if B:
                    size = max(abs(A), B*B)
                    assert 0 < h <= 191*size**2
                points.append((hh, w))
    print("rational translates checked", len(points))
    return points


def coefficients(bound):
    a = [0, 1]
    for n in range(2, bound+1):
        p = next((d for d in range(2, isqrt(n)+1) if n % d == 0), n)
        if n == p:
            if p in BAD:
                an = 0 if p == 2 else -1
            else:
                an = -sum(chi(x*(x-10)*(x-17), p) for x in range(p))
        else:
            an = a[p]*a[n//p]
            if p not in BAD and n % (p*p) == 0:
                an -= p*a[n//(p*p)]
        a.append(an)
    return a


def rational_convolution(points, bound):
    a = coefficients(bound)
    c = [F(0)]*(bound+1)
    H = [F(0)]
    for n in range(1, bound+1):
        H.append(H[-1]+F(1, n))
    pairs = [(h*k, w) for h, w in points for k, _ in points if h*k <= bound and w]
    for d, w in pairs:
        for m in range(1, bound//d+1):
            c[d*m] += w*F(a[m], m)
    for q in [1, 101]:
        def twist(n):
            return 1 if q == 1 else chi(n, q)
        lhs = sum(twist(n)*c[n]*(H[bound]-H[n])**2 for n in range(1, bound+1))
        rhs = sum(w*twist(d)*sum(twist(m)*F(a[m], m)*(H[bound]-H[d*m])**2
                                  for m in range(1, bound//d+1)) for d, w in pairs)
        assert lhs == rhs and lhs
    print("finite rational convolution checked through", bound, "on", len(pairs), "pairs")


def main():
    tables = {}
    for q, m, n, target in [(3, 2, 2, F(1)), (31, 6, 18, F(-1, 3)),
                            (101, 29, 58, F(1, 29))]:
        tables[q], mean = character_table(q, m, n)
        assert mean == target
    points = rational_rows(tables)
    rational_convolution(points, 384)


if __name__ == "__main__":
    main()
