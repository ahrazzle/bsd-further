"""Exact checks for the local calculations in incidence-character-ratios.md."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt


def expectations(mu, linear, lam, z):
    # linear = a_p / p
    def prob(e):
        return (1 + e*mu)/2

    def factor(e):
        return 1 - linear*z*e + lam*z*z

    g1 = sum(prob(e)*factor(e) for e in (-1, 1))
    g2 = m2 = m3 = 0
    for e, f in product((-1, 1), repeat=2):
        w = prob(e)*prob(f)*factor(e*f)
        g2 += w
        m2 += w*(1-z*e)*(1-z*f)
        m3 += w*(1-z*e)*(1+z*e*f)
    return g1, g2, m2, m3


def principal(linear, lam, z):
    def factor(x):
        return 1 - linear*x + lam*x*x

    def k(j):
        t = z**j
        return (1+lam*t)/((1+lam*t)**2-linear**2*t)

    def p(j):
        return k(j)/(1-lam*z**j)

    q1 = (1-lam*z)/(1-lam*z*z)/k(1)
    q2 = (factor(z)**2 * factor(z**3) * (1-lam*z**2)
          * (1-lam*z**6) * (p(2)/p(4))**2)
    q3 = (factor(z) * factor(z**2)**2 * (1-lam*z**4)**2
          * p(1)*p(2)/(p(3)*p(4)))
    return q1, q2, q3


cases = 0
for p in (3, 5, 7, 11, 13, 17, 31, 101):
    for a in range(-isqrt(4*p), isqrt(4*p)+1):
        lam, mu, linear = Q(1, p), Q(a, p+1), Q(a, p)
        for z in (Q(0), Q(1, 9), Q(1, 2), Q(3, 5), Q(1)):
            g1, g2, m2, m3 = expectations(mu, linear, lam, z)
            assert g1 == 1+lam*z*z-linear*z*mu
            assert g2 == 1+lam*z*z-linear*z*mu**2
            assert m2 == (1+lam*z*z)*(1-z*mu)**2-linear*z*(mu-z)**2
            assert m3 == ((1+lam*z*z)*(1-(z+z*z)*mu+z*mu**2)
                          -linear*z*(mu**2-(z+z*z)*mu+z))
            if z == 1:
                q1, q2, q3 = principal(linear, lam, z)
                assert g1 == q1
                assert (1-lam)*g2 == (1-lam**2)*(1-mu**3)
                assert m2 == m3 == (1+lam)*(1-mu)**3
                assert m2/q2 == m3/q3 == (1-lam**2)**(-2)
                for e, f in product((-1, 1), repeat=2):
                    w = (1+e*mu)*(1+f*mu)*(1+lam-e*f*linear)/(4*g2)
                    assert w == (1+e*mu)*(1+f*mu)*(1-e*f*mu)/(4*(1-mu**3))
            cases += 1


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


jets = 0
h = Jet(0, 1)
for normalized_trace in map(Q, (-2, -1, 0, 1, 2)):
    linear = normalized_trace*h
    mu = linear/(1+h*h)
    for i in range(13):
        z = Q(i, 12)
        g1, g2, m2, m3 = expectations(mu, linear, h*h, z)
        q1, q2, q3 = principal(linear, h*h, z)
        assert g1 == q1 and g2 == 1+h*h*z*z
        assert m2 == q2 and m3 == q3
        jets += 1

assert Q(2*6, 3**2)*Q(4, 2)**2 == Q(16, 3)
assert Q(4**2, 2**4)*Q(3*4, 2) == 6
print(f"{cases} local test cases, {jets} Taylor expansions, c2=16/3, c3=6")
