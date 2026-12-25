#!/usr/bin/env python3
"""Finite checks for local masses, an actual degree-five pencil and two cutoffs."""
from fractions import Fraction as F
from itertools import product
from math import exp, fsum, gcd, isqrt, log, prod

PRIMES = (12043, 12373, 13259, 13337, 13399, 15361)


def curve(x):
    return x*(x-10)*(x-17)


def derivative_num(x):
    return ((((x-1)*x-111)*x-615)*x+456)*x+170


def quintic(p):
    # y^2 = x(x-10)(x-17), g=(x+1)y/(x^2+1).
    # g^2=(x+1)^2*curve(x)/(x^2+1)^2. The five critical x-coordinates
    # give ten distinct critical values over the algebraic closure.
    assert all(p % d for d in range(2, isqrt(p)+1))
    assert gcd(p, 2*5*7*17*curve(-1)*101*290) == 1
    roots = [x for x in range(p) if derivative_num(x) % p == 0]
    assert len(roots) == 5
    values = set()
    for x in roots:
        y2 = curve(x)
        num = (x*x+1)*(2*y2+(x+1)*(3*x*x-54*x+170))-4*x*(x+1)*y2
        assert num == derivative_num(x)
        z = ((x+1)**2*y2*pow(x*x+1, -2, p)) % p
        assert z != 0
        values.add(z)
    assert len(values) == 5
    r = [0]*(p+1)
    r[p] = 1  # O maps to infinity
    ys = {y*y % p: y for y in range((p+1)//2)}
    leg = [-1]*p
    for sq in ys:
        leg[sq] = int(sq != 0)
    for x in range(p):
        sq = curve(x) % p
        if sq not in ys:
            continue
        den = (x*x+1) % p
        for y in set((ys[sq], -ys[sq])):
            v = ((x+1)*y*pow(den, -1, p)) % p if den else p
            r[v] += 1
    a = -sum(leg[curve(x) % p] for x in range(p))
    assert sum(r) == p+1-a and max(r) <= 5 and a*a <= 4*p
    unbranched = [k for t, k in enumerate(r) if t == p or t*t % p not in values]
    second = sum(k*(k-1) for k in unbranched)
    assert abs(second-(p+1)) <= 32*p**.5+200
    no_root = sum(k == 0 for k in r[2:p])
    assert no_root*10 >= p
    return a, no_root, leg


def quadratic(p, a, leg):
    # x-pencil and pencil through -(1,12) with slope (y+12)/(x-1).
    b = []
    for model in (0, 1):
        syms = [leg[(curve(t) if not model else (26+t*t)**2-4*(t+12)**2) % p]
                for t in range(p)]+[model]
        z = syms.count(0)
        assert z in (0, 4)
        assert 2*syms.count(1)+z == p+1-a
        assert 2*syms.count(-1)+z == p+1+a
        for sign in (1, -1):
            integral = F(syms.count(sign), p)+F(z, 2*p)
            assert integral == F(p+1-sign*a, 2*p)
        b.append(z)
    return b


def U(p, a, q):
    l = 1/p
    r, s = 0., 1.
    total = s
    for n in range(20):
        num = q*(1-l*q**n)*(l*a+l*q**(n+1)*(1-l+l*(1+q)*q**n))
        off = l*q*q*(1-l*q**n)*(1-l*q**(n-1))*(1-q**n) if n else 0.
        den = (1+l*q**(n+1))*(1-l*l*q**(2*n+3))
        r, s = s, (num*s-off*r)/den
        total += s
    return total/(1-l*l*q)


def calibration(p, a, no_root):
    B = 1+1/p
    A = no_root/p
    r = p**(-1/3)
    tau = 3*(r+r*r)
    assert tau <= A/2
    assert B*(4/p**.5/(1-4/p**.5)+1/p**2)/(1-1/p**2) < tau/2
    disk = (1-1/p)*r/(1-r)
    for q in (0., .125, .5, .9375, 1.):
        u = U(p, a, q)
        rho = 1-tau/A+B/A*(u-1)
        assert .25 <= rho <= 1
        integral = 3*disk + (p-2-no_root)/p + A*rho
        assert abs(integral-B*u) < 2e-15
    assert abs(U(p, a, 1)-p*(p+1)/((p-1)*(p+1-a))) < 2e-15
    c = F(a*(p-1)+1, p*p)
    return B, tau, A, float(c)


def truncation(cal, t):
    X = max(cal)
    assert min(cal)**2 > X
    total = exact = 0.
    scale = prod(B for B, tau, A, c in cal.values())
    exact = 1+sum(c*p**(-1/t) for p, (B, tau, A, c) in cal.items())
    for mask in product((False, True), repeat=len(cal)):
        mass = const = 1.
        first = 0.
        for mark, (p, (B, tau, A, c)) in zip(mask, cal.items()):
            mass *= A if mark else B+tau-A
            if mark:
                c0 = 1-tau/A
                c1 = B*c/A
                const *= c0
                first += c1*p**(-1/t)/c0
        theta = const*(1+first)
        assert abs(theta) <= 1
        total += mass*theta
    assert abs(total/scale-exact) < 3e-15
    print(f"t={t}, weighted mean/B-product {total/scale:.9f}")


def perturb(n):
    def g(s):
        u = exp(s)
        return exp(-u-1/(1-exp(-u))**.5)
    h = 23/n
    return h*(g(-18)+g(5)+fsum((2+2*(j % 2))*g(-18+j*h)
                                     for j in range(1, n)))/6


def main():
    cal, branches = {}, set()
    for p in PRIMES:
        a, no_root, leg = quintic(p)
        b = quadratic(p, a, leg)
        branches.update(b)
        print(f"p={p}, a={a}, empty disks={no_root}, branch counts={b}")
        cal[p] = calibration(p, a, no_root)
    assert branches == {0, 4}
    for t in (3, 6, 24):
        truncation(cal, t)
    I = perturb(4000)
    assert abs(I-perturb(8000)) < 2e-14
    print(f"half-integral in (19) about {I:.11f}")


if __name__ == "__main__":
    main()
