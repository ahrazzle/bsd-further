"""Finite checks for the local coefficients and reflection in circle-density.md."""
from fractions import Fraction
from math import exp, fsum, gcd, isqrt, pi, sqrt


CURVES = {389: (0, 1, 1, -2, 0), 1088: (0, 1, 0, -25, 39)}


def discriminant(curve, a, b):
    a1, a2, a3, a4, a6 = CURVES[curve]
    return b*b*(a1*a+a3*b)**2 + 4*b*(a**3+a2*a*a*b+a4*a*b*b+a6*b**3)


def order_data(d, p):
    """Index exponent, maximal-order character."""
    if not d:
        return None, None
    v = 0
    while d % p == 0:
        v += 1
        d //= p
    if p == 2:
        if v % 2:
            assert v >= 3
            return (v-3)//2, 0
        if d % 4 == 3:
            assert v >= 2
            return (v-2)//2, 0
        return v//2, (1 if d % 8 == 1 else -1)
    if v % 2:
        return v//2, 0
    return v//2, (1 if pow(d, (p-1)//2, p) == 1 else -1)


def c_local(p, k, t, chi):
    if t is None or k <= 2*t:
        return 0 if k % 2 else p**(k//2)
    return p**t * chi**k


def binary_coefficients(curve, a, b):
    a1, a2, a3, a4, a6 = CURVES[curve]
    if b == 1:
        return 1, a1*a+a3, -(a**3+a2*a*a+a4*a+a6)
    assert a == 1
    return -(1+a2*b+a4*b*b+a6*b**3), a1*b+a3*b*b, b


def slope_checks(curve, p, depth):
    q = p**depth
    slopes = [(a, 1) for a in range(q)] + [(1, b) for b in range(0, q, p)]
    gram = [[0]*(depth+1) for _ in range(depth+1)]
    branches = 0
    for a, b in slopes:
        d = discriminant(curve, a, b)
        t, chi = order_data(d, p)
        A, B, C = binary_coefficients(curve, a, b)
        assert B*B-4*A*C == d
        assert A % p
        branches += int(d % p == 0)
        prev, coeff = 1, 1
        increments = [1]
        for k in range(1, depth+1):
            m = p**k
            roots = sum((A*y*y+B*y+C) % m == 0 for y in range(m))
            coeff = roots-coeff
            assert coeff == c_local(p, k, t, chi), (curve, p, a, b, k)
            increments.append(roots-prev)
            prev = roots
            if m <= 16:
                # Independent complete Ramanujan sum after the hyperbolic plane.
                total = 0
                for y in range(m):
                    for z in range(m):
                        value = A*y*y+B*y*z+C*z*z
                        total += m*(value % m == 0)-(m//p)*(value % (m//p) == 0)
                assert total*p == coeff*(p-1)*m*m
        for i, x in enumerate(increments):
            for j, y in enumerate(increments):
                gram[i][j] += x*y
    if p > 2 and curve % p:
        n = len(slopes)
        assert gram[1][1] == n-branches
        for i in range(2, depth+1):
            assert gram[i][i] == (p-1)*branches
            assert all(gram[i][j] == 0 for j in range(i))
    print("curve, prime, depth, slopes checked", curve, p, depth, len(slopes))


def polynomial_checks():
    for p in (2, 3, 5, 7, 17, 389):
        for t in range(9):
            for chi in (-1, 0, 1):
                coeffs = [(-chi if i % 2 else 1)*p**(i//2) for i in range(2*t+1)]
                for i, a in enumerate(coeffs):
                    assert a*p**t == coeffs[2*t-i]*p**i
                if chi == 1:
                    assert sum(Fraction(a, p**i) for i, a in enumerate(coeffs)) == 1
    print("local polynomial reflection through exponent 8 verified exactly")


def c_global(d, n):
    p, out = 2, 1
    while p*p <= n:
        k = 0
        while n % p == 0:
            k += 1
            n //= p
        if k:
            out *= c_local(p, k, *order_data(d, p))
        p += 1
    if n > 1:
        out *= c_local(n, 1, *order_data(d, n))
    return out


def reflection_checks():
    """Floating-point diagnostics only. Gaussian and its second-moment weight."""
    tests, squares, worst = 0, 0, 0.
    for curve in CURVES:
        for a in range(-4, 6):
            for b in range(1, 5):
                d = discriminant(curve, a, b)
                if d <= 0 or gcd(a, b) != 1:
                    continue
                sq = isqrt(d)**2 == d
                tests += 1
                squares += sq
                Y = 0.7*sqrt(d)
                coeff = [c_global(d, m) for m in range(1, int(10*max(Y, d/Y))+1)]
                for j in (0, 1):
                    def direct(m):
                        v = pi*(m/Y)**2
                        return (2*v if j else 1)*exp(-v)

                    def dual(m):
                        v = pi*(m*Y/d)**2
                        return (1-2*v if j else 1)*exp(-v)

                    lhs = 2/Y * fsum(c*direct(m) for m, c in enumerate(coeff, start=1))
                    rhs = 2/sqrt(d) * fsum(c*dual(m) for m, c in enumerate(coeff, start=1))
                    if sq:
                        rhs += 1-(0 if j else sqrt(d)/Y)
                    worst = max(worst, abs(lhs-rhs))
    assert squares and tests > squares and worst < 1e-12
    print("Gaussian diagnostics, slopes, squares, largest discrepancy", tests, squares, worst)


if __name__ == "__main__":
    for label in CURVES:
        for prime, exponent in ((2, 8), (3, 4), (5, 3), (7, 3), (17, 2), (389, 1)):
            slope_checks(label, prime, exponent)
    polynomial_checks()
    reflection_checks()
