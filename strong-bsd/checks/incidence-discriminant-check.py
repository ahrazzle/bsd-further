"""Local checks for incidence-discriminant.md. No BSD value is assumed."""
from fractions import Fraction as Fr
from itertools import product
from math import exp, log, sqrt


def check_parity():
    total = 0
    for a, b, c, d in product(range(8), repeat=4):
        n = Fr(a+b, 2) - 2*d
        m = Fr(a-b, 2) + 4*d - 2*c
        keep = n.denominator == m.denominator == 1 and (n-m) % 2 == 0
        assert keep == (a % 2 == b % 2 == 0)
        total += 1
    print(total, "phase parity tests passed")


def check_recursion():
    total = 0
    for p, x, y in product((3, 5, 11), (Fr(2, 3), Fr(3, 7)), (Fr(1, 3), Fr(3, 4))):
        l, q = Fr(1, p), x*y
        h = [1]
        for n in range(1, 10):
            h.append(h[-1]*(1-l*q**(n-1))/(1-q**n))

        def s(n, eta):
            return sum(h[j]*h[n-j]*eta**j for j in range(n+1))

        for eta in (l/x, l/y):
            d = 0
            for n in range(1, 10):
                d = ((eta-l)*(1-l*l*q**(n-1))*s(n-1, eta)+l*(1+eta)*d)/(1+l)
                assert d == (1+l*q**n)*s(n, eta) - (1+l)*s(n, q*eta)
                assert (1-q**n)*s(n, eta) == (
                    (1+eta)*(1-l*q**(n-1))*s(n-1, eta)
                    - eta*(1-l*l*q**(n-2))*s(n-2, eta))
                total += 1
    print(total, "exact polynomial and difference recursions passed")


def local(p, ap, x, y):
    l, q = 1/p, x*y
    f = lambda a: 1-l*ap*a+l*a*a
    omega = f(1)/(1+l)**2
    kappa = omega-2/(1+l)

    def step(u, r, d, v):
        eta = l/u
        r = (1-v*q)/((1+eta)*(1-l*v)-eta*(1-l*l*v/q)*r)
        d = r*((eta-l)*(1-l*l*v)+l*(1+eta)*d)/(1+l)
        return r, d

    weight, base, v = 1, 1, 1
    a = b = c = rx = ry = dx = dy = 0
    log_ratio = 0
    for n in range(1, 10000):
        t = v*q
        rx, dx = step(x, rx, dx, v)
        ry, dy = step(y, ry, dy, v)
        dn_ratio = ((1-t)/(1-l*l*v)*(1-l*l*t*t)/(1-l*l*v*v)*f(v)/f(l*t))
        weight *= q*dn_ratio/(rx*ry)
        base += weight
        a += weight*dx/(omega*(1+l*t))
        b += weight*dy/(omega*(1+l*t))
        c += weight*dx*dy/(omega*(1-t)*(1-l*l*t))
        log_ratio += log((1-l*l*t)*(1-t)*f(l*t)/((1-l*t)**2*f(t)))
        for u in (x, y):
            log_ratio += log((1-l*u*v)/(1-l*l*u*v))
        v = t
        if t < 1e-18 and weight < 1e-18*base:
            break
    else:
        raise ArithmeticError("diagonal series did not reach test tolerance")
    incident = base + c*((1+l)/l-omega) - kappa*(a+b-2*c)
    err = abs((1-l)*exp(log_ratio)*incident-1)
    assert err < 2e-11, (p, x, y, err)
    ordinary = (1-(1+l)*c/(l*incident))/(1-l)
    expected = (1-l*q)/((1-l*x)*(1-l*y))
    scaled = abs(ordinary/expected-1)/(l**1.5*(1-x)*(1-y))
    assert scaled < 15, (p, x, y, scaled)
    return err, scaled


def check_local():
    data = []
    for p in (3, 5, 7, 17, 101, 1009, 10007):
        for ap in (-int(2*sqrt(p)), 0, int(2*sqrt(p))):
            for x, y in ((.62, .67), (.7, .98), (.97, .95), (.99, .99)):
                data.append(local(p, ap, x, y))
    print(len(data), "diagonal tests, max incidence error", max(z[0] for z in data))
    print("max scaled ordinary discrepancy", max(z[1] for z in data))


if __name__ == "__main__":
    check_parity()
    check_recursion()
    check_local()
