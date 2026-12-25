"""Rational checks for incidence-character-overlap.md, with no external dependencies."""
from fractions import Fraction as Q
from itertools import product, combinations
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



def power1(x, exponent):
    assert x.c[0] == 1
    t = x-1
    return 1+exponent*t+exponent*(exponent-1)*t*t/2


def local(traces, weights):
    h = Jet(0, 1)
    law = {e: (2*h*h if e == 0 else 1)/(2*(1+h*h)) for e in (-1, 0, 1)}
    laws = []
    for a in traces:
        raw = {e: 1/(1-h*a*e+h*h*e*e) for e in law}
        norm = sum(law[e]*raw[e] for e in law)
        laws.append({e: raw[e]/norm for e in law})
    result = sum(law[e]*prod(power1(f[e], b) for f, b in zip(laws, weights))
                 for e in law)
    loss = sum(weights[i]*weights[j]*(traces[i]-traces[j])**2
               for i, j in combinations(range(len(traces)), 2))
    assert result == 1-h*h*loss/2


expansions = 0
for weights in ((Q(1, 2), Q(1, 2)), (Q(1, 3), Q(2, 3)), (Q(1, 4),)*4):
    for traces in product(range(-2, 3), repeat=len(weights)):
        local(traces, weights)
        expansions += 1

D = 15121
assert all(D % n for n in range(2, isqrt(D)+1))
assert D % 8 == 1
assert all(pow(D, (p-1)//2, p) == 1 for p in (3, 5, 7, 17))
assert pow(-3, (D-1)//2, D) == 1
assert (-3) % 8 == 5
assert [pow(-3, (p-1)//2, p) == 1 for p in (5, 7, 17)] == [False, True, False]
assert 2*2+2*sum((1, 1, 2, 1, 0, 1)) == 16
assert prod((16, 64, 64, 256)) == 2**14 * 2**10
for inert_F, inert_H in product(range(2), repeat=2):
    total = 4*inert_F + 4*(1-inert_F)*inert_H
    assert total == 4*max(inert_F, inert_H)
    assert (4//2**max(inert_F, inert_H))**4 * 2**total == 4**4

# Torsion at 3 for the good twist.
def bit(a):
    return int(a % 3 == 2)


tor1 = bit(170) + 2*bit(-10)
tor2 = bit(10) + 2*bit(-70)
assert len({0, tor1, tor2, tor1 ^ tor2}) == 4

# Pair restrictions on one support coordinate, with D and -3 as the two bits.
def legal(z):
    return all((z[i]^z[j]) in (0, i^j) for i, j in combinations(range(4), 2))


survivors = {z for z in product(range(4), repeat=4) if legal(z)}
assert survivors == {tuple(b^(a*i) for i in range(4)) for a in (0, 1) for b in range(4)}
assert all(z == (0, 0, 0, 0) for z in survivors if z[0] == z[2] == 0)

patterns = 0
for xs in product(range(4), repeat=4):
    if not xs[0] or not xs[2]:
        continue
    parity = 0
    doubles = 0
    for v in product(range(2), repeat=4):
        values = [a*b for a, b in zip(v, xs)]
        if values[0]^values[1]^values[2]^values[3]:
            continue
        parity += 1
        if len(set(values)) > 1:
            continue
        if any(v) and not values[0]:
            # Both support coordinates would vanish by the preceding survivors test.
            continue
        doubles += 1
    assert parity <= 8 and doubles <= 2 and parity*doubles <= 16
    assert doubles == 1 or len(set(xs)) == 1
    patterns += 1

# The two moving-prime local torsion planes are graphs differing by the identity.
for col1, col2 in product(range(4), repeat=2):
    plane = {(a+2*b, (a*col1)^(b*col2)) for a, b in product(range(2), repeat=2)}
    twist = {(u, v^u) for u, v in plane}
    assert plane & twist == {(0, 0)}

print(f"{expansions} Taylor checks, 4 moving prime types, {patterns} quotient patterns, "
      f"{len(survivors)} support patterns, 16 plane pairs")
