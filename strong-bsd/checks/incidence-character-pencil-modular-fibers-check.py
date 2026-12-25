#!/usr/bin/env python3
"""Numerical normalizations for the real modular arc of conductor 19040."""

from fractions import Fraction as Q
from math import exp, pi, sqrt, log, sin

N = 19040
P_BAD = {2: 0, 5: -1, 7: -1, 17: -1}


def coefficients(limit):
    a = [0]*(limit+1)
    a[1] = 1
    for p in range(2, limit+1):
        if any(p % q == 0 for q in range(2, int(sqrt(p))+1)):
            continue
        if p in P_BAD:
            a[p] = P_BAD[p]
        else:
            squares = [0]*p
            for y in range(p):
                squares[y*y % p] += 1
            a[p] = p - sum(squares[x*(x-10)*(x-17) % p] for x in range(p))
        for m in range(2, 1+limit//p):
            a[p*m] = a[p]*a[m]
            if m % p == 0 and p not in P_BAD:
                a[p*m] -= p*a[m//p]
    return a


def agm(a, b):
    for _ in range(20):
        a, b = (a+b)*0.5, sqrt(a*b)
    return a


omega = pi/agm(sqrt(17), sqrt(7))
form = coefficients(1000)
primitive = [0] + [v/i for i, v in enumerate(form[1:], 1)]


def evaluate(u, sequence):
    y = exp(u)/sqrt(N)
    q = exp(-2*pi*y)
    acc = 0.0
    for j in range(min(1000, 1+int(41/(2*pi*y))), 0, -1):
        acc = q*(sequence[j]+acc)
    return acc


def inverse(a, b, sequence, value):
    rising = evaluate(b, sequence) > evaluate(a, sequence)
    for _ in range(44):
        mid = 0.5*(a+b)
        if (evaluate(mid, sequence) < value) == rising:
            a = mid
        else:
            b = mid
    return 0.5*(a+b)


def inspect():
    print("Real primitive period", omega)
    print("Fricke center", evaluate(0, primitive), "f", evaluate(0, form))
    points = [0]
    for j in range(512):
        a, b = j/64, (j+1)/64
        if evaluate(a, form)*evaluate(b, form)<0:
            points.append(inverse(a, b, form, 0))
    points.append(8)
    print("Critical levels", [(u, evaluate(u, primitive)/omega) for u in points])
    n = 8192
    du = 8/n
    signed = 0
    for j in range(n):
        u = (j+0.5)*du
        signed += u*u*evaluate(u, form)*exp(u)/sqrt(N)
    signed *= 2*pi*du
    print("Full Mellin coefficient", signed, "normalized by full period", signed/(2*omega))


    assert len(points) == 3
    top = evaluate(points[1], primitive)
    assert abs(evaluate(0, primitive)) < 1e-11
    assert abs(signed/(2*omega)-3.48392505938217146539) < 1e-11

    # Unwrapped positive half with c_phi divided out.
    m = 512
    total = 0.0
    for k in range(m):
        phase = pi*(k+0.5)/m
        v = top*sin(phase/2)**2
        near = inverse(0, points[1], primitive, v)
        far = inverse(points[1], 8, primitive, v)
        assert near < far
        total += (far*far-near*near) * top*pi*sin(phase)/(2*m)
    print("Numerical inverse integral", total, "error", abs(total-signed))
    assert abs(total-signed) < 1e-4


def certify():
    # The reciprocal bound (1-ratio)^-1 on the first omitted term.
    radius = Q(24, 25)
    ratio = radius*Q(1002, 1001)**2
    tail = 2*1001**2 * radius**996 / (1-ratio)
    assert 0 < tail < Q(1, 100)
    assert form[1:5] == [1, 0, 0, 0]
    scale = 2**64
    bounds = []
    for j in range(96):
        left = right = scale
        upper = 0
        for n in range(5, 1001):
            b = (n-1)*form[n]
            upper += b*(right if b > 0 else left)
            left = left*j//100
            right = (right*(j+1)+99)//100
        bounds.append(upper)
    assert max(bounds) < -3*scale

    def at(q, integrate):
        # Integer interval recursions with powers rounded outwards.
        l = h = 0
        for n in range(1000, 0, -1):
            divisor = n if integrate else 1
            l = l*q.numerator//q.denominator + form[n]*scale//divisor
            h = -((-h)*q.numerator//q.denominator) - (-form[n]*scale//divisor)
        factor = q if integrate else 1
        return Q(l, scale)*factor-tail, Q(h, scale)*factor+tail

    assert at(Q(74, 100), False)[0] > 0
    assert at(Q(75, 100), False)[1] < 0
    assert at(Q(74, 100), True)[0] > Q(3, 5)
    print("Certified 96 derivative intervals and three endpoint bounds")


def agm_checks():
    for y in (1.0, 1.25, 2.0, 6.0, sqrt(N)):
        q = exp(-pi*y)
        theta2 = 2*sum(q**((j+0.5)**2) for j in range(15))
        theta3 = 1+2*sum(q**(j*j) for j in range(1, 15))
        lam = (theta2/theta3)**4
        result = agm(1, sqrt(1-lam))/agm(1, sqrt(lam))
        assert abs(result/y-1) < 1e-12
        assert abs(y/result-1) < 1e-12
    print("Real Legendre parameter and complementary AGM checks passed")


if __name__ == "__main__":
    certify()
    agm_checks()
    inspect()
