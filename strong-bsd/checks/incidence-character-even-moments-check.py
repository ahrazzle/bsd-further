"""Finite arithmetic checks for incidence-character-even-moments.md."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt, prod

S = (2, 3, 5, 7, 17)


def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n)+1))


def trace(p):
    a = 0
    for t in range(p):
        k = pow(t*(t-10)*(t-17), (p-1)//2, p)
        if k:
            a -= 1 if k == 1 else -1
    return a


def check_signs(p):
    a = trace(p)
    m, r = Q(-a, p-3), Q(a, p+1)
    ell = {s: Q(p, p+1-s*a) for s in (-1, 1)}
    assert -1 < m < 1
    for k in (0, 1, 2, 3):
        raw = {s: (1+s*m)*ell[s]**k/2 for s in (-1, 1)}
        norm = sum(raw.values())
        mk = (raw[1]-raw[-1])/norm
        if k == 0:
            assert mk == m
        if k == 1:
            assert mk == Q(-4*a, (p-3)*(p+1)-a*a)
        if k == 2:
            m1 = Q(-4*a, (p-3)*(p+1)-a*a)
            assert mk == (m1+r)/(1+m1*r)
        for x in (Q(0), Q(1, 3), Q(1)):
            g = {s: 1+x*x/p+(p-3)*x*s/p for s in (-1, 1)}
            mean = sum(g[s]*raw[s] for s in (-1, 1))/norm
            assert mean == 1+x*x/p+(p-3)*x*mk/p
            if k == 0:
                assert mean == 1-a*x/p+x*x/p


def sieve(z):
    ps = [p for p in range(2, z+1) if prime(p) and p not in S]
    ds = [1]
    for p in ps:
        ds += [d*p for d in ds if d*p <= z]
    def rho(p):
        return Q(4*p-3, p*p)
    def density(d):
        return prod((rho(p) for p in ps if d % p == 0), start=Q(1))
    def mobius(d):
        return (-1)**sum(d % p == 0 for p in ps)
    h = {d: prod((rho(p)/(1-rho(p)) for p in ps if d % p == 0),
                 start=Q(1)) for d in ds}
    g = sum(h.values())
    y = {d: mobius(d)*h[d]/g for d in ds}
    lam = {d: sum(mobius(j//d)*y[j] for j in ds if j % d == 0)/density(d)
           for d in ds}
    assert lam[1] == 1
    assert all(sum(lam[d]*density(d) for d in ds if d % j == 0) == y[j] for j in ds)
    assert sum(lam[d]*lam[e]*density(d*e//gcd(d, e))
               for d, e in product(ds, repeat=2)) == 1/g
    print("sieve", z, "support", len(ds))


def completed_residues(p):
    a = trace(p)
    m = Q(-a, p-3)
    totals = [[Q(0), Q(0)], [Q(0), Q(0)]]
    for u, v in product(range(p), repeat=2):
        k = pow(u*v*(9*v-10*u)*(9*v-17*u), (p-1)//2, p)
        mu = m if k == 0 else (1 if k == 1 else -1)
        for i, eps in enumerate((-1, 1)):
            totals[int(k == 0)][i] += (1+eps*Q(mu))/2
    for row, count in zip(totals, ((p-1)*(p-3), 4*p-3)):
        assert row == [count*(1-m)/2, count*(1+m)/2]


if __name__ == "__main__":
    ps = [p for p in range(2, 301) if prime(p) and p not in S]
    for p in ps:
        check_signs(p)
    for p in ps[:5]:
        completed_residues(p)
    print("local laws", len(ps), "joint residue checks", 5)
    sieve(210)
