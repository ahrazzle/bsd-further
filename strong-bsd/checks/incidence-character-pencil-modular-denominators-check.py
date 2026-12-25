#!/usr/bin/env python3
"""Exact torsion and determinant identities and numerical theta normalizations."""

from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import cos, exp, gcd, isqrt, pi, prod, sin, sqrt

P, Q0 = (1, 12), (8, 12)
TORSION = (None, (0, 0), (10, 0), (17, 0))
S = (10, 0)

def add(P, R):
    if P is None or R is None:
        return R if P is None else P
    x, y = map(Q, P)
    X, Y = map(Q, R)
    if x == X and y == -Y:
        return None
    slope = ((3*x*x - 54*x + 170)/(2*y) if x == X else (Y-y)/(X-x))
    Z = slope*slope + 27 - x - X
    W = slope*(x-Z) - y
    assert W*W == Z*(Z-10)*(Z-17)
    return Z, W


def mul(a, R):
    if a < 0:
        return mul(-a, (R[0], -R[1])) if R is not None else None
    S = None
    for _ in range(a):
        S = add(S, R)
    return S


@cache
def data(R):
    if R is None:
        return 1, 0, 1, 1
    a, c = R[0].numerator, R[0].denominator
    b = isqrt(c)
    assert b*b == c
    bad = prod(p for p, x in ((2, 0), (5, 0), (7, 10), (17, 0))
               if (a-x*c) % p == 0)
    h, remainder = divmod((a-10*c)**2 + 70*c*c, bad)
    assert h > 0 and not remainder
    return a, b, bad, h


def delta(R, U):
    a, b, d, _ = data(R)
    A, B, D, _ = data(U)
    return Q((a*B*B-A*b*b)**2, d*D)


def exact():
    points = [add(add(mul(i, P), mul(j, Q0)), T)
              for i, j, T in product(range(-2, 3), range(-2, 3), TORSION)]
    assert len(set(points)) == 100
    signs = set()
    for R in points:
        a, b, d, h = data(R)
        signs.add((d, R is not None and R[0] < 17))
        _, B, D, _ = data(add(R, S))
        assert h == 70*(Q(b**4, d) + Q(B**4, D))
        normalized = []
        for T in TORSION:
            A, B, D, H = data(add(R, T))
            assert h == H
            if D <= 2:
                normalized.append(D)
            if T is not None:
                r = T[0]
                m = prod(r-s for s in (0, 10, 17) if s != r)
                X, Z = r*a + (m-r*r)*b*b, a-r*b*b
                assert X*B*B == A*Z
                assert D*X*X == abs(m)*d*A*A
                assert D*Z*Z == abs(m)*d*B**4
        assert len(normalized) == 1
        for U in points:
            A, B, D, H = data(U)
            C = data(add(R, U))[1]
            F = data(add(R, mul(-1, U)))[1]
            assert abs(a*B*B - A*b*b) == gcd(d, D)*C*F
            assert delta(R, U)+delta(add(R, S), U) == Q(h*H, 70)
    assert len(signs) == 16
    mean = sum(sqrt(d) for d, _ in signs)/len(signs)
    expected = (1+sqrt(2))*(1+sqrt(35)+sqrt(85)+sqrt(119))/8
    assert abs(mean-expected) < 1e-12
    print("Exact determinant pairs", len(points)**2, "joint signatures",
          len(signs), "bad factor", mean)


def agm(a, b):
    for _ in range(15):
        a, b = 0.5*(a+b), sqrt(a*b)
    return a


def theta():
    omega = pi/agm(sqrt(17), sqrt(7))
    imag = pi/agm(sqrt(17), sqrt(10))
    q = exp(-pi*imag/omega)

    def th(i, w, Q=q):
        if i in (3, 4):
            return 1+2*sum(Q**(n*n)*cos(2*n*w)*(-1)**(n*(i-3))
                           for n in range(1, 12))
        if i == 1:
            return 2*sum((-1)**n*Q**((n+.5)**2)*sin((2*n+1)*w)
                         for n in range(12))
        return 2*sum(Q**((n+.5)**2)*cos((2*n+1)*w) for n in range(12))

    deriv = 2*sum((-1)**n*(2*n+1)*q**((n+.5)**2) for n in range(12))
    D = (omega/(pi*deriv))**2
    theta3 = th(3, 0)
    assert abs(theta3**2 - omega*sqrt(17)/pi) < 1e-13
    assert abs(D-1/(sqrt(70)*theta3**2)) < 1e-13
    means = []
    for j in (0, 1):
        vals = []
        for k in range(256):
            w = pi*k/256
            first = th(4 if j else 1, w)
            second = th(1 if j else 4, w+pi/2)
            a = 70*D**2 * (first**4+second**4)
            assert abs(a - th(3, 2*w)/theta3) < 1e-12
            vals.append(D*first**2)
        means.append(sum(vals)/len(vals))
        assert abs(means[-1]-D*th(2+j, 0, q*q)) < 1e-13
    mean_det = sum(v*v for v in means)/2
    assert abs(mean_det - pi/(70*sqrt(17)*2*omega)) < 1e-13
    ratio = (means[1]**2-means[0]**2)/(2*mean_det)
    assert abs(ratio-sqrt(Q(7, 17))) < 1e-13
    print("Full real period", 2*omega, "Haar a", 1/theta3)
    print("Conditional means", means, "Haar determinant square", mean_det)


if __name__ == "__main__":
    exact()
    theta()
