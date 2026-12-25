"""Finite checks for incidence-selmer-mass.md, using synthetic lattices.

The tests do not compute a Selmer group or certify a BSD value.
"""
from collections import Counter
from cmath import exp
from math import comb, gcd, pi, sqrt


def quadratic_lifts():
    for q in (3, 5, 7, 11, 13, 17, 19):
        count = Counter((m*m) % q**3 for m in range(q**3))
        assert count[0] == q and max(count.values()) == 2*q
        assert all(v == 2 for d, v in count.items() if d % q)
    print("all quadratic lift counts passed at seven primes")


def mixed_mass(k, u):
    # Model M=Z, h(m)=m^2, torsion of order 6, b_k=k^2.
    # H includes a linear height term and a bounded error.
    d, b = gcd(k, 6), k*k
    f, h = [0j]*(k*d), [0j]*(k*d)
    for m in range(-150, 151):
        for t in range(6):
            j = m % k + k*(t % d)
            f[j] += exp(-2*u*m*m)
            h[j] += exp(u*(-2*m*m + 2*m - (t % 4)/7))
    roots = [exp(2j*pi*j/k) for j in range(k)]
    numerator = 0j
    for a in range(k):
        for c in range(d):
            vals = [roots[(a*j + c*(j//k)*(k//d)) % k] for j in range(k*d)]
            numerator += (sum(x*w for x, w in zip(f, vals))
                          * sum(x*w.conjugate() for x, w in zip(h, vals)))
    constrained = k*d*sum(x*y for x, y in zip(f, h))
    assert abs(numerator/constrained - 1) < 1e-11
    result = b*numerator/(sum(f)*sum(h))
    expected = b*sum(exp(-pi*pi*j*j/(k*k*u)) for j in range(-200, 201))
    assert abs(result/expected - 1) < 3*abs(u)
    return abs(result/expected - 1)


def main():
    quadratic_lifts()
    for u in (.003, .003 + .0008j):
        errors = [mixed_mass(k, u) for k in (2, 3, 8, 19, 32, 59, 96)]
        print("u", u, "max relative error vs Gaussian", max(errors))
    for z in (5, 20, 100, 500):
        gamma_ratio = 4**z/comb(2*z, z)
        assert abs(gamma_ratio/sqrt(pi*z) - 1 - 1/(8*z)) < 1/(40*z*z)
    print("model gamma ratios passed")


if __name__ == "__main__":
    main()
