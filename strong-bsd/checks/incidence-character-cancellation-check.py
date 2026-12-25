"""Rational checks for incidence-character-cancellation.md, with no external dependencies."""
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



def local(lam, linear, x, z):
    """Work with lambda = 1/p and linear = a_p/p."""
    def f(t):
        return 1-linear*t+lam*t*t

    def k(t):
        return (1+lam*t)/((1+lam*t)**2-linear**2*t)

    def m(t):
        return (lam+k(t))/(1+lam)

    def P(t):
        return k(t)/(1-lam*t)

    mu = linear/(1+lam)
    g = 1+lam*z*z-linear*z*mu
    e0 = {e: (1 if e else 2*lam)/(2*(1+lam)) for e in (-1, 0, 1)}
    norm = sum(p/f(e) for e, p in e0.items())
    assert norm == m(Q(1))
    em = {e: p/f(e)/norm for e, p in e0.items()}
    norm_s = sum(p*f(z*e) for e, p in em.items())
    assert norm_s == (lam+k(Q(1))*g)/(lam+k(Q(1)))
    es = {e: p*f(z*e)/norm_s for e, p in em.items()}
    if z == 1:
        assert es == e0
    test = sum(p*(1-x*e) for e, p in es.items())
    assert test == 1-x*k(Q(1))*mu*(1-z)*(1-lam*z)/(lam+k(Q(1))*g)
    principal_s = (1-lam*z)/(1-lam*z*z)/m(z)
    principal_test = (f(x)/f(x*z)*(1-lam*x*x)/(1-lam*x*x*z*z)
                      * P(x*x*z)/P(x*x*z*z))
    return norm_s/principal_s, test/principal_test, em, es, norm_s, test


cases = jets = 0
for p in (3, 5, 17, 31):
    for a in range(-isqrt(4*p), isqrt(4*p)+1):
        for x, z in product((Q(1, 4), Q(1, 2), Q(1)), (Q(0), Q(3, 5), Q(1))):
            r, h, _, _, _, _ = local(Q(1, p), Q(a, p), x, z)
            if z == 1:
                assert r == h == 1
            cases += 1

h = Jet(0, 1)
for a, i, j in product(range(-2, 3), range(7), range(5)):
    r, b, _, _, _, _ = local(h*h, a*h, Q(i, 6), Q(j, 4))
    assert r == b == 1
    jets += 1

traces = (1, -2, -4)
z = (Q(1, 2), Q(1, 3), Q(2, 3))
x = (Q(1, 3), Q(2, 5), Q(3, 4))
primes = (3, 5, 7)
laws = [local(Q(1, p), Q(a, p), u, v) for p, a, u, v in zip(primes, traces, x, z)]
scale = prod(l[4]*l[5] for l in laws)
left = right = 0
for signs in product((-1, 0, 1), repeat=3):
    P = 1 - sum(Q(a*e, 2*p)*v for p, a, e, v in zip(primes, traces, signs, z))
    Qtest = (1+sum(signs))**4
    D = prod(1-Q(a*e, p)*v+Q(e*e, p)*v*v for p, a, e, v in zip(primes, traces, signs, z))
    g = prod(1-e*u for e, u in zip(signs, x))
    pm = prod(l[2][e] for l, e in zip(laws, signs))
    psg = prod(l[3][e]*(1-e*u)/l[5] for l, e, u in zip(laws, signs, x))
    left += pm*g*P**2*Qtest
    right += scale*psg*P**2/D*Qtest
assert left == right
for d in (Q(0), Q(1), Q(1, 3), Q(7, 2), Q(16)):
    for r in (0, 2, 4):
        assert (1+d)**r/(1+d)*(2+2*d)/(2+d) == 2*(1+d)**r/(2+d)
print(f"{cases} rational cases, {jets} Taylor checks, 27 joint states, 15 scale checks")
