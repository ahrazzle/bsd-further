"""Checks for incidence-character-squareparts.md. Run in Python 3."""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod

S = (2, 3, 5, 7, 17)
M = 57120


def prime(p):
    return p > 1 and all(p % j for j in range(2, isqrt(p)+1))


def symbol(n, p):
    v = pow(n, (p-1)//2, p)
    assert v
    return 1 if v == 1 else -1


def point():
    u, v = 20667435546419, 80929558137503
    r = (19, 23, 29, 31)
    p = (57250513979, 152985932207, 620323029457, 98080025741)
    assert all(18 < z <= 36 for z in r) and all(map(prime, p))
    assert gcd(u, v) == 1 and (u % M, v % M) == (179, 383)
    assert 21*u < 9*v < 46*u
    assert tuple(a*b*b for a, b in zip(p, r)) == (u, v, 9*v-10*u, (9*v-17*u)//4)
    D, R = prod(p), prod(r)
    x, y = Fraction(9*D*v, u), Fraction(6*D*D*R, u*u)
    assert y*y == x*(x-10*D)*(x-17*D)
    a, b = 9*v, u
    for _ in range(4):
        a, b = (a*a-170*b*b)**2, 4*a*b*(a-10*b)*(a-17*b)
        assert gcd(a, b) == 1
    sample = (179, 383, 1657, 101)
    for j in range(4):
        assert p[j] % 8 == sample[j] % 8
        for q in (5, 7, 17):
            assert symbol(p[j], q) == symbol(sample[j], q)
    assert all(symbol(c, p[0]) == symbol(p[1], p[0]) for c in p[2:])
    for i, j, c in ((2, 1, -10), (3, 1, -17), (3, 2, -7)):
        assert symbol(p[i], p[j]) == symbol(c*p[0], p[j])
    print("prime tuple", p, "D", D)


def local(p):
    a = 0
    count = {-1: 0, 1: 0}
    for t in range(p):
        f = t*(t-10)*(t-17)
        if f % p:
            eps = symbol(f, p)
            a -= eps
            count[eps] += 1
    j = Fraction(p-1, p-3)
    for eps in (-1, 1):
        h0 = Fraction(count[eps], p-3)
        h1 = Fraction(1, 2)
        assert (h0+4*j*h1/(p-1))/(1+4*j/(p-1)) == Fraction(p+1-eps*a, 2*(p+1))
    assert Fraction(p*p*(p-3), (p-1)**3)*(1+4*j/(p-1))*Fraction(p-1, p)**4 == 1-Fraction(1, p*p)
    # A point on each excluded projective line. Move transversely at depth two.
    for u, v, du, dv in ((0, 1, 1, 0), (1, 0, 0, 1),
                         (9, 10, 0, 1), (9, 17, 0, 1)):
        signs = []
        for k in range(1, p):
            U, V = u+p*p*k*du, v+p*p*k*dv
            D = U*V*(9*V-10*U)*(9*V-17*U)
            assert D % (p*p) == 0
            signs.append(symbol(D//(p*p), p))
        assert sum(signs) == 0


def harmonic():
    # Test the four-variable convolution on a dyadic shell.
    Z = 18
    def wt(p):
        a = -sum(symbol(t*(t-10)*(t-17), p) for t in range(p) if t*(t-10)*(t-17) % p)
        return Fraction(p-1, p-3-a)
    lhs = Fraction()
    values = [v for v in range(Z+1, 2*Z+1) if gcd(v, M) == 1]
    for rs in product(values, repeat=4):
        if any(gcd(rs[i], rs[j]) > 1 for i in range(4) for j in range(i)):
            continue
        R = prod(rs)
        lhs += prod(wt(p) for p in range(2, 2*Z+1) if prime(p) and R % p == 0)/R
    rhs = Fraction()
    # Each rt here is squarefree for the convolution coefficient.
    def mobius(v):
        return 0 if any(v % (p*p) == 0 for p in range(2, isqrt(v)+1)) else 1
    vals = [k for k in range(1, 2*Z+1) if mobius(k) and gcd(k, M) == 1]
    def kernel(k):
        return sum((Fraction(1, n*k) for n in range(Z//k+1, (2*Z)//k+1) if gcd(n, M) == 1), Fraction())
    # Combine the four variables incrementally using the local polynomial.
    state = {(1, 1, 1, 1): Fraction(1)}
    for p in [p for p in range(2, 2*Z+1) if prime(p) and p not in S]:
        weight = wt(p)
        new = {}
        for ts, c in state.items():
            for mask in range(16):
                ds = tuple(t*(p if mask >> i & 1 else 1) for i, t in enumerate(ts))
                if max(ds) > 2*Z:
                    continue
                k = mask.bit_count()
                new[ds] = c*(-1)**k*(1-k*weight)
        state = new
    ks = {v: kernel(v) for v in vals}
    for ds, c in state.items():
        rhs += c*prod(ks[v] for v in ds)
    assert lhs == rhs > 0
    print("dyadic convolution", lhs)


if __name__ == "__main__":
    point()
    ps = [p for p in range(2, 151) if prime(p) and p not in S]
    for p in ps:
        local(p)
    print("local distributions through 150", len(ps))
    harmonic()
