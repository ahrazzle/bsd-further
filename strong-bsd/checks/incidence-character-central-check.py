"""Rational checks for incidence-character-central.md, with no external dependencies."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod


class Jet:
    """Q[h]/h^3. Use h = 1/sqrt(p)."""
    def __init__(self, x, y=0, z=0):
        self.c = x.c if isinstance(x, Jet) else (Q(x), Q(y), Q(z))

    def __eq__(self, other):
        return self.c == Jet(other).c

    def __add__(self, other):
        return Jet(*(a+b for a, b in zip(self.c, Jet(other).c)))

    __radd__ = __add__

    def __mul__(self, other):
        a, b, c = self.c
        x, y, z = Jet(other).c
        return Jet(a*x, a*y+b*x, a*z+b*y+c*x)

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1)*other

    def __rsub__(self, other):
        return other + (-1)*self

    def __truediv__(self, other):
        x, y, z = Jet(other).c
        return self * Jet(1/x, -y/x**2, y*y/x**3-z/x**2)

    def __rtruediv__(self, other):
        return Jet(other)/self

    def __pow__(self, j):
        assert j == 2
        return self*self


def local(lam, linear, x, z, j):
    """linear is a_p / p."""
    mu = linear/(1+lam)
    def f(v):
        return 1 - linear*v + lam*v*v

    def P(v):
        return (1+lam*v)/((1-lam*v)*((1+lam*v)**2-linear**2*v))

    m = 0
    for a, b in product((-1, 1), repeat=2):
        c = b if j == 2 else -a*b
        m += (1+a*mu)*(1+b*mu)*(1-x*a)*(1-x*c)*f(z*a*b)/4
    if j == 2:
        check = (1+lam*z*z)*(1-x*mu)**2-linear*z*(mu-x)**2
        principal = (f(x)**2*f(x*x*z)*(1-lam*x*x)**2
                     * (1-lam*x**4*z*z)*(P(x*z)/P(x**3*z))**2)
    else:
        check = ((1+lam*z*z)*(1-(x+x*x)*mu+x*mu**2)
                 -linear*z*(mu**2-(x+x*x)*mu+x))
        principal = (f(x)*f(x*x)*f(x*z)*(1-lam*x*x)
                     * (1-lam*x**4)*(1-lam*x*x*z*z)
                     * P(x)*P(x*z)/(P(x**3)*P(x**3*z)))
    assert check == m
    return (1-lam*z*z)*m, principal


cases = 0
for p in (3, 7, 17, 31):
    for a in range(-isqrt(4*p), isqrt(4*p)+1):
        for x, z, j in product((Q(1, 4), Q(1, 2), Q(1)), (Q(0), Q(3, 5), Q(1)), (2, 3)):
            value, principal = local(Q(1, p), Q(a, p), x, z, j)
            if x == z == 1:
                assert value/principal == (1-Q(1, p*p))**(-2)
            cases += 1

h = Jet(0, 1)
jets = 0
for a, i, k, j in product(range(-2, 3), range(7), range(5), (2, 3)):
    value, principal = local(h*h, a*h, Q(i, 6), Q(k, 4), j)
    assert value == principal
    jets += 1


def constants(d):
    d = Q(d)
    c2 = 4*(3+d)**2/((2+d)*(1+d)**2)
    c3 = 6*(3+d)/(1+d)**2
    assert c2 == (2**2*(4+2*d)/(2+d)**2)*((3+d)/(1+d))**2/2
    assert c3 == (2*4*(2+2*d)/(2*(1+d))**2)*3*(3+d)/(1+d)/2
    return c2, c3


assert constants(0) == (18, 18)
assert constants(1) == (Q(16, 3), 6)
for k in range(40):
    constants(Q(k, 7))

# Exact expansion at s = 0 in a three-prime model.
traces = {5: -2, 7: 4, 11: 0}
primes = sorted(traces)
mus = [Q(traces[p], p+1) for p in primes]
xs = [Q(1, k+2) for k in range(3)]
terms = []
for powers in product(range(3), repeat=3):
    n = prod(p**a for p, a in zip(primes, powers))
    b = prod((1, -traces[p], p)[a] for p, a in zip(primes, powers))
    terms.append((powers, n, Q(b, n)))

for j in (2, 3):
    direct = 0
    for signs in product((-1, 1), repeat=6):
        e, f = signs[:3], signs[3:]
        g = f if j == 2 else [-a*b for a, b in zip(e, f)]
        prob = prod((1+mu*a)*(1+mu*b)/4 for mu, a, b in zip(mus, e, f))
        test = prod((1-x*a)*(1-x*b) for x, a, b in zip(xs, e, g))
        approx = sum(coeff*prod((a*b)**k for (a, b, k) in zip(e, f, powers))
                     for powers, n, coeff in terms)
        direct += prob*test*approx
    factorized = prod(local(Q(1, p), Q(traces[p], p), x, Q(1), j)[0]/(1-Q(1, p))
                      for p, x in zip(primes, xs))
    assert direct == factorized

print(f"{cases} rational cases, {jets} Taylor checks, 42 transitions, 2 finite products")
