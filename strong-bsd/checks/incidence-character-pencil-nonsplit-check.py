#!/usr/bin/env python3
"""Independent finite checks for nonsplit transfer and the two truncations."""
from fractions import Fraction as F
from math import exp, fsum, isqrt, log, prod


class Jet:
    """Q[q] modulo q^(N+1)."""
    N = 9

    def __init__(self, terms):
        self.a = terms if isinstance(terms, dict) else {0: terms}
        self.a = {i: F(x) for i, x in self.a.items() if x and i <= self.N}

    @classmethod
    def cast(cls, b):
        return b if isinstance(b, cls) else cls(b)

    def __add__(self, b):
        a = self.a.copy()
        for j, x in self.cast(b).a.items():
            a[j] = a.get(j, 0)+x
        return Jet(a)

    __radd__ = __add__

    def __neg__(self):
        return Jet({i: -x for i, x in self.a.items()})

    def __sub__(self, b):
        return self+(-b)

    def __rsub__(self, b):
        return -self+b

    def __mul__(self, b):
        a = {}
        b = self.cast(b)
        for i, x in self.a.items():
            for j, y in b.a.items():
                if i+j <= self.N:
                    a[i+j] = a.get(i+j, 0)+x*y
        return Jet(a)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert n >= 0
        result = Jet(1)
        for _ in range(n):
            result *= self
        return result

    def __truediv__(self, b):
        b = self.cast(b)
        assert b.a[0] == 1
        c = {}
        for j in range(self.N+1):
            c[j] = self.a.get(j, 0)-sum(x*c[j-i]
                for i, x in b.a.items() if 0 < i <= j)
        return Jet(c)


def transfer(p, a, q, N):
    l = F(1, p)
    r, s = 0, F(1)
    vals = [s]
    for n in range(N):
        den = (1+l*q**(n+1))*(1-l*l*q**(2*n+3))
        num = q*(1-l*q**n)*(l*a+l*q**(n+1)*(1-l+l*(1+q)*q**n))
        off = l*q**2*(1-l*q**n)*(1-l*q**(n-1))*(1-q**n) if n else 0
        r, s = s, (num*s-off*r)/den
        vals.append(s)
    return vals


def newton(p, a, q, N):
    l = F(1, p)
    t0, t1 = 0, F(1)
    basis = F(1)
    vals = [t1]
    for n in range(N):
        w = (1-q**(n+1))*(1+l*q**(n+1))*(1-l*l*q**(2*n+3))
        v = q*l*(a+q**(n+1)*(1-l+l*(1+q)*q**n))
        t0, t1 = t1, (v*t1-l*q*q*t0)/w
        basis *= (1-l*q**n)*(1-q**(n+1))
        vals.append(t1*basis)
    return vals


def test_transfer():
    tested = 0
    for p in (3, 5, 7, 11, 1031):
        l = F(1, p)
        b = isqrt(4*p)
        for a in sorted(set((-b, -1, 0, 1, b))):
            for q in (F(1, 3), F(2, 3), F(9, 10)):
                assert transfer(p, a, q, 8) == newton(p, a, q, 8)
            vals = transfer(p, a, F(1), 10)
            r = vals[1]
            assert vals == [r**k for k in range(11)]
            U = 1/((1-l*l)*(1-r))
            assert U == F(p*(p+1), (p-1)*(p+1-a))
            assert U*(1-a*l+l)*(1-l)**2 == 1-l*l
            q = Jet({1: 1})
            u = sum(transfer(p, a, q, Jet.N))/(1-l*l*q)
            g = sum(newton(p, a, q, Jet.N))
            for i in range(Jet.N):
                j = 2*i+1
                g *= (1-q**j)*(1-l*l*q**(j+2))/((1-l*l*q**j)*(1-q**(j+2)))
            assert ((1-q)*u).a == g.a
            assert u.a.get(1, 0) == l*a*(1-l)+l*l
            if p > 1024:
                assert sum(abs(x) for x in (u-1).a.values()) < F(1, 5)
            tested += 1
    return tested


def local(D, p):
    if not D:
        return 0, 1
    v = 0
    while D % p == 0:
        D //= p
        v += 1
    if v % 2:
        return v//2, 0
    return v//2, (1 if pow(D, (p-1)//2, p) == 1 else -1)


def test_roots():
    count = 0
    for p in (3, 5, 7):
        l = F(1, p)
        roots = []
        for j in range(5):
            m = p**j
            v = [0]*m
            for x in range(m):
                v[x*x % m] += 1
            roots.append(v)
        for D in range(-80, 81):
            if not D or D % (p**4) == 0:
                continue
            k, chi = local(D, p)
            rr = [v[D % len(v)] for v in roots]
            val = (1-l)*sum(r*l**j for j, r in enumerate(rr))+l**5*rr[4]
            assert val == (1+l)*(1-(1-chi)*l**(k+1)/(1-chi*l))
            for q in (F(1, 7), F(3, 4), F(1)):
                M = (1-l*l)*(1-chi*l*q)/((1-chi*l)*(1-l*q))
                assert M == (1+l)*(1-(1-chi)*l*(1-q)/((1-chi*l)*(1-l*q)))
            count += 1
    return count


def sample_curve(X):
    prime = bytearray([1])*(X+1)
    for p in range(2, isqrt(X)+1):
        if prime[p]:
            for i in range(p*p, X+1, p):
                prime[i] = 0
    traces = {}
    for p in range(1024, X+1):
        if not prime[p]:
            continue
        leg = [-1]*p
        for x in range(1, (p+1)//2):
            leg[(x*x) % p] = 1
        leg[0] = 0
        traces[p] = -sum(leg[x*(x-10)*(x-17) % p] for x in range(p))
    return traces


def sample():
    # Here p^2 > X for every included prime. The Taylor coefficients are linear.
    X = 8192
    traces = sample_curve(X)
    values = list(range(-80, 81))+[1031, -1031, 1031**2, -1031**2, 2*1031**2]
    for t in (3, 6, 24):
        primes = []
        for p, a in traces.items():
            assert p*p > X and a*a <= 4*p
            l = 1/p
            q = p**(-1/t)
            u = 1+(l*a*(1-l)+l*l)*q
            assert abs(u-1) < .2
            primes.append((p, l, q, u))
        split = prod((1-l)/(1-l*q) for p, l, q, u in primes)
        unsplit = []
        for D in values:
            logs = []
            for p, l, q, u in primes:
                k, chi = local(D, p)
                g = (1+l)*(1-(1-chi)*l**(k+1)*(1-q)*u/(1-chi*l))
                assert 0 < g <= 1+l
                logs.append(log((1-l*l)/((1-l*q)*g)))
            V = exp(fsum(logs))
            if D >= 0 and isqrt(D)**2 == D:
                assert abs(V-split) < 3e-14
            else:
                unsplit.append(V)
        assert min(unsplit) > split
        print(f"{len(values)} test values, {len(traces)} primes, t={t}, "
              f"split {split:.8f}, nonsplit minimum {min(unsplit):.8f}")
        # Grouping by integer index here permits at most one prime per term.
        finite_sum = 1+fsum(u-1 for p, l, q, u in primes)
        rectangular_product = prod(u for p, l, q, u in primes)
        assert abs(finite_sum-rectangular_product) > 1e-7
        print(f"integer cutoff {finite_sum:.8f}, rectangular product "
              f"{rectangular_product:.8f}")


if __name__ == "__main__":
    print("transfer trace pairs", test_transfer())
    print("root-count cases", test_roots())
    sample()
