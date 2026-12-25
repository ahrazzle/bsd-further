"""Finite checks of the covering average. No Selmer or rank computations."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
from runpy import run_path

constants = run_path(str(Path(__file__).with_name(
    "incidence-character-geometric.py")))["constants"]


def f(x):
    return x*(x-10)*(x-17)


def selection():
    # Section x-t in |m[O]|. Its residual pair has y^2 = f(t).
    limit = 2**15
    bad = 2*3*5*7*17
    spf = list(range(limit+1))
    for p in range(2,isqrt(limit)+1):
        if spf[p] == p:
            for q in range(p*p,limit+1,p):
                spf[q] = min(spf[q],p)
    primes = [p for p in range(2,limit+1) if spf[p] == p and bad % p]
    valid = [q for q in range(1,limit+1) if gcd(q,bad) == 1]
    results = Counter()
    repeated = 0
    for t in range(-25,76):
        d = f(t)
        expected = 0 if d < 0 or isqrt(d)**2 != d else (1 if d == 0 else 2)
        values = {p:pow(d,(p-1)//2,p) for p in primes}
        assert all(v in (0,1,p-1) for p,v in values.items())
        lam = {p:1 if v in (0,1) else -1 for p,v in values.items()}
        tau = {p:int(v == 0) for p,v in values.items()}
        sieve = 2*prod((v*v+v)//2 for v in lam.values())-prod(tau.values())
        assert sieve == expected
        lq = {1:1}
        tq = {1:1}
        for q in valid[1:]:
            p = spf[q]
            lq[q] = lam[p]*lq[q//p]
            tq[q] = tau[p]*tq[q//p]
        for p in primes:
            if p*p > limit:
                break
            assert lq[p*p] == 1 and tq[p*p] == tau[p]
        for p in primes[:6]:
            for ell in primes[:6]:
                if p == ell:
                    continue
                assert (2*lq[p*ell]-tq[p*ell] ==
                        2*lam[p]*lam[ell]-tau[p]*tau[ell])
                if expected == 1:
                    assert 2*lq[p*ell]-tq[p*ell] == 1
                    assert Q(2*lam[p]-tau[p],2)*Q(2*lam[ell]-tau[ell],2) == Q(1,4)
                    repeated += 1
        # A finite numerical check of the averages, separate from the sieve.
        assert abs(Q(2*sum(lq.values())-sum(tq.values()),len(valid))-expected) < Q(1,10)
        results[expected] += 1
    assert all(results[i] for i in range(3))
    print("quintic sections by twice the weight",dict(results),
          "double-root products",repeated)


def lattice():
    tests = 0
    for m in range(5,19):
        a = m-2
        A,B,C = Q(a*(a+1),2),Q(a,2),Q(1)
        assert A*C-B*B == Q(m*(m-2),4)
        for t,x,y in product(range(-3,4),repeat=3):
            h = Q(a*x*x+y*y+(t-a*x-y)**2,2)
            u,v = x-Q(t,m),y-Q(t,m)
            assert h == A*u*u+2*B*u*v+C*v*v+Q(t*t,2*m)
            tests += 1
        for k in (6,12,24,48):
            u,v = constants(k)
            num,den = 3*2**(2*k),m*(m-2)
            j = isqrt(num//den)
            assert j*j*den <= num < (j+1)**2*den
            assert 0 < 1-u*v*Q(j,k*2**k) < 1
    print(tests,"translated quadratic forms and 56 rational scales")


def sizes():
    # A finite abelian group modeling torsion, and a square-order test group.
    tests = 0
    for m in (6,24,120,720):
        for tor in ((1,),(5,),(2,8),(4,4)):
            elts = list(product(*(range(h) for h in tor)))
            images = {tuple(m*x % h for x,h in zip(g,tor)) for g in elts}
            dm = sum(all(m*x % h == 0 for x,h in zip(g,tor)) for g in elts)
            assert len(images)*dm == len(elts)
            for b,r,ell in product(range(6),range(6),(2,5,7,12)):
                xm = sum(m*x % ell == 0 for x in range(ell))**2
                hm = xm*m**r*len(elts)//len(images)
                k = m*hm
                z = Q(dm*(m*k)**r,hm*k**b)
                assert z == Q(k**r,xm*k**b)
                assert r <= b or z >= m
                tests += 1
    print(tests,"single-limit scale checks on finite groups")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    selection()
    lattice()
    sizes()
