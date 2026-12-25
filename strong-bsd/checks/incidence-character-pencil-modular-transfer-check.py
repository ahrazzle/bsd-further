#!/usr/bin/env python3
"""Congruence class conservation and a numerical rank-three theta test."""

from fractions import Fraction as Q
from collections import defaultdict
from functools import cache
from itertools import product
from math import cos, exp, isqrt, pi, prod, sqrt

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


def reduction(R, p):
    if R is None or R[0].denominator % p == 0:
        return None
    return tuple(x.numerator * pow(x.denominator, -1, p) % p for x in R)


def class_checks():
    points = [add(add(mul(i, P), mul(j, Q0)), T)
              for i, j, T in product(range(-2, 3), range(-2, 3), TORSION)]
    for primes in ((), (3,), (11,), (3, 11), (13, 19)):
        classes = defaultdict(list)
        for R in points:
            classes[tuple(reduction(R, p) for p in primes)].append(R)
        for C in classes.values():
            left = sum((delta(A, B)+delta(add(A, S), B))/2
                       for A, B in product(C, repeat=2))
            right = Q(sum(data(A)[3] for A in C)**2, 140)
            assert left == right
        print("Good primes", primes, "nonempty classes", len(classes))


def theta_test(m, torsion_detected, t):
    # Model group Z^2 + C2. The quotient labels are (i mod m, optionally T).
    # H=2i^2+3j^2. Nontrivial characters on T vanish in the weighted sum.
    r = 2 if torsion_detected else 1
    I, torsion = m*r, 2
    alpha, beta, y0 = sqrt(2), sqrt(3), 0.91
    modes = range(-6, 7)
    coefficients = {n: exp(-pi*y0*n*n) for n in modes}
    Theta = sum(coefficients.values())
    classes = defaultdict(float)
    for i, j in product(range(-18, 19), repeat=2):
        w = i*alpha+j*beta
        a = sum(coefficients[n]*cos(2*pi*n*w) for n in modes) / Theta
        shifted = sum(exp(-pi*(k+w-round(w))**2/y0) for k in range(-7, 8))
        assert abs(a - shifted/(sqrt(y0)*Theta)) < 1e-12
        mass = a*exp(-(2*i*i+3*j*j)/(2*t))
        for T in range(torsion):
            classes[i % m, T % r] += mass
    assert len(classes) == I
    direct = sum(v*v for v in classes.values()) / (2*pi*t)**2

    def shifted_gaussian(s, d):
        return sum(exp(-2*pi*pi*t*(k+round(s)-s)**2/d) for k in range(-8, 9))

    freq = 0
    for h in range(m):
        inner = sum(coefficients[n]*shifted_gaussian(n*alpha+h/m, 2) *
                    shifted_gaussian(n*beta, 3) for n in modes)
        freq += inner*inner
    prefactor = torsion**2/(6*Theta**2*I)
    assert freq >= 1
    assert abs(direct - prefactor*freq) < 1e-12
    return freq


if __name__ == "__main__":
    class_checks()
    for m, detect in product((2, 3, 5), (False, True)):
        factors = [theta_test(m, detect, t) for t in (0.5, 1.0, 2.0)]
        assert factors[0] >= factors[1] >= factors[2] >= 1
        print("m", m, "torsion detected", detect,
              "normalized factors", *(round(v, 9) for v in factors))
