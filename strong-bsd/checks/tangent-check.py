"""Finite checks for tangent-recovery.md and ordinary-real.md, Python 3.10+.

The checks cover elementary matrix and coefficient identities only.
"""
from fractions import Fraction
from itertools import product
from math import comb, factorial, gcd, isqrt

zero = (0, 0, 0, 0)
I = (1, 0, 0, 1)


def add(x, y, m):
    return tuple((a+b) % m for a, b in zip(x, y))


def scale(c, x, m):
    return tuple((c*a) % m for a in x)


def mul(x, y, m):
    a, b, c, d = x
    e, f, g, h = y
    return ((a*e+b*g) % m, (a*f+b*h) % m,
            (c*e+d*g) % m, (c*f+d*h) % m)


def inv(x, m):
    a, b, c, d = x
    return scale(pow(a*d-b*c, -1, m), (d, -b, -c, a), m)


def cubic(B, X):
    P = 5
    A = mul(inv(add(B, scale(-1, I, P), P), P), B, P)
    T = mul(A, X, P)
    T2 = mul(T, T, P)
    TX = mul(T, X, P)
    # -A X^3 + 3 AXAX^2 + 3 AX^2 AX - 6 (AX)^3
    terms = [(-1, mul(TX, X, P)), (3, mul(T2, X, P)),
             (3, mul(TX, T, P)), (-6, mul(T2, T, P))]
    out = zero
    for c, matrix in terms:
        out = add(out, scale(c, matrix, P), P)
    return out


def difference(B, C, m):
    cn, y = I, zero
    for n in range(4):
        matrix = add(mul(B, cn, m), scale(-1, I, m), m)
        y = add(y, scale((-1)**(3-n)*comb(3, n), inv(matrix, m), m), m)
        cn = mul(cn, C, m)
    return mul(y, add(B, scale(-1, I, m), m), m)


def mv(a, v, m):
    return ((a[0]*v[0]+a[1]*v[1]) % m, (a[2]*v[0]+a[3]*v[1]) % m)


def lin(v, w, m):
    return tuple((a+b) % m for a, b in zip(v, w))


def e(v, w, m):
    return (v[0]*w[1]-v[1]*w[0]) % m


def compose(g, h, m):
    a, v, w, u = g
    b, v1, w1, u1 = h
    return (mul(a, b, m), lin(v, mv(a, v1, m), m), lin(w, mv(a, w1, m), m),
            (u+u1-e(v, mv(a, w1, m), m)) % m)


def probe(g, m):
    a, v, w, u = g
    rt = inv(add(a, scale(-1, I, m), m), m)
    return (u-e(mv(rt, v, m), w, m)) % m


def same_precision(X, lift, s):
    m = 5**(s+1)
    assert (lift[0]*lift[3]-lift[1]*lift[2]) % m == 1
    g = (scale(-1, I, m), (1, 3), (2, 1), 7)
    u = (lift, (3, 1), (1, 1), 4)
    def left_second(v, w, h):
        vw = compose(v, w, m)
        return (probe(compose(vw, h, m), m)-probe(compose(v, h, m), m)
                -probe(compose(w, h, m), m)+probe(h, m)) % m
    found = False
    for v0, w0 in product([(1, 0), (0, 1)], repeat=2):
        v = (I, v0, (5, 10), 8)
        w = (I, (15, 5), w0, 10)
        test = (left_second(v, w, compose(g, u, m))-left_second(v, w, g)) % m
        target = -(5**s)*pow(4, -1, m)*e(mv(X, v0, m), w0, m) % m
        assert test == target
        found |= bool(test)
    assert found


def matrix_tests():
    sl = [x for x in product(range(5), repeat=4) if (x[0]*x[3]-x[1]*x[2]) % 5 == 1]
    dom = {x for x in sl if (x[0]+x[3]) % 5 != 2}
    stabilizer = [x for x in sl if all(mul(b, x, 5) in dom for b in dom)]
    assert stabilizer == [I] and len(dom) == 95
    count = 0
    for a, b, c in product(range(5), repeat=3):
        X = (a, b, c, -a % 5)
        if X == zero:
            continue
        if (a*a+b*c) % 5 != 0:
            B = scale(-1, I, 5)
        else:
            B = next(v for v in sorted(dom) if cubic(v, X) != zero)
        t = cubic(B, X)
        assert t != zero
        for s in (1, 2, 3):
            m = 5**(3*s+1)
            # Lift I+5^s X to an actual unit-determinant matrix.
            A, B1, C1 = 1+5**s*a, 5**s*b, 5**s*c
            C = (A, B1, C1, (1+B1*C1)*pow(A, -1, m) % m)
            out = difference(B, C, m)
            assert out == scale(5**(3*s), t, m)
            same_precision(X, C, s)
            count += 1
    print("Admissible matrices", len(dom), "right stabilizer", len(stabilizer))
    print("Cubic tests", count, "same-precision mixed differences", 4*count)


def trace(p):
    if p == 2:
        return 0
    if p == 17:
        return -1
    return -sum(0 if (v := x**3+x*x-25*x+39) % p == 0
                else 1 if pow(v, (p-1)//2, p) == 1 else -1 for x in range(p))


def curve_tests():
    m = 27200
    for b, c in ((-8557, 673), (21907, 4411)):
        assert b*b+151 == 4*m*c and gcd(b, 2*m) == 1
        assert (338595+55759*b) % 128 == 0
        assert (338595+55759*b) % 17
    assert trace(151) == -8 and trace(5) == -4
    nmax = 160
    aa = [0, 1]
    for n in range(2, nmax+1):
        p = next((q for q in range(2, isqrt(n)+1) if n % q == 0), n)
        a = trace(p)*aa[n//p]
        if n % (p*p) == 0 and p not in (2, 17):
            a -= p*aa[n//(p*p)]
        aa.append(a)
    # Classical rational bounds on pi and a rational square-root bracket.
    assert 329848**2 < 1088*10000**2 < 329849**2
    xmin, xmax = Fraction(2*314159, 10*329849), Fraction(2*314160, 10*329848)
    assert xmax < Fraction(1, 5)
    def exp_minus(x, k):
        return sum((-x)**j/factorial(j) for j in range(k+1))
    lo, hi = Fraction(8265, 10000), Fraction(8266, 10000)
    assert lo < exp_minus(xmax, 7) and exp_minus(xmin, 8) < hi
    lower = sum(aa[n]*(lo if aa[n] >= 0 else hi)**n for n in range(1, nmax+1))
    upper = sum(aa[n]*(hi if aa[n] >= 0 else lo)**n for n in range(1, nmax+1))
    tail = 2*hi**(nmax+1)*((nmax+1)-nmax*hi)/(1-hi)**2
    print("Lower, upper, tail (Fricke)", *(f"{float(x):.10g}" for x in (lower, upper, tail)))
    assert upper < Fraction(-11, 4) and tail < Fraction(1, 10**9)


if __name__ == "__main__":
    matrix_tests()
    curve_tests()
