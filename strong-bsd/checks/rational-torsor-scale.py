"""Rational checks for the moving averages in rational-torsor-scale.md."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def weights(n, r):
    """All D_{n,r}(d), starting at index 1. Index 0 is unused."""
    assert n>0 and r>=0
    cutoff = 2**(n+1)
    size = n*n
    powers = Counter({1:1})
    for _ in range(n):
        nxt = Counter()
        for u,count in powers.items():
            for k in range(size+1,2*size+1):
                nxt[u*k] += count
        powers = nxt
    scale = size**n
    assert sum(powers.values()) == scale and max(powers) == 2**n*scale
    # Average (1-l/(2U))_+^n for every positive integer l needed.
    kernel = [Q(0)]*(cutoff+1)
    for u,count in powers.items():
        divisor = scale*(2*u)**n
        for ell in range(1, (2*u-1)//scale+1):
            kernel[ell] += Q(count*(2*u-ell*scale)**n,divisor)
    for _ in range(r):
        kernel = [Q(0)]+[
            sum((kernel[m*j]/m for m in range(1,cutoff//j+1)),Q(0))
            for j in range(1,cutoff+1)]
    assert kernel[cutoff] == 0
    assert all(kernel[j] >= kernel[j+1] >= 0 for j in range(1,cutoff))
    return [kernel[d]/2-(kernel[2*d] if 2*d<=cutoff else 0) for d in range(cutoff+1)]


def direct(n, r, d):
    def at(u, x, j):
        if j==0:
            return max(Q(0), 1-x/u)**n
        return sum((at(u,m*x,j-1)/m for m in range(1,int(u/x)+1)),Q(0))

    terms = []
    for js in product(range(1,n*n+1),repeat=n):
        u = prod(1+Q(j,n*n) for j in js)
        terms.append(at(u,Q(d,2),r)/2-at(u,Q(d),r))
    return sum(terms)/len(terms)


def alternating(n, r):
    """Use the coefficients of zeta(s)*(1-2^(-s))^r in two orders."""
    w = weights(n,r)
    v = [(-1)**j*comb(r,j) for j in range(r+1)]
    a = sum(w[d]*sum(v[j] for j in range(r+1) if d%2**j==0)
            for d in range(1,len(w)))
    b = sum(c*sum(w[2**j::2**j]) for j,c in enumerate(v))
    assert a==b
    # Initial Taylor terms of (1-exp(-x))^r and pole cancellation.
    for i in range(r+1):
        assert sum(c*(-j)**i for j,c in enumerate(v)) == (
            prod(range(1,r+1)) if i==r else 0)
    assert Q(1,2)*2-1==0 and (Q(1,2)-1)*Q(-1,2)==Q(1,4)
    return a


if __name__=="__main__":
    tests = 0
    for n in range(1,4):
        for r in range(4):
            w = weights(n,r)
            for d in range(1,len(w)):
                assert direct(n,r,d)==w[d]
                tests += 1
    assert weights(1,0)==[0,Q(-1,8),Q(1,4),Q(1,8),0]
    print("direct comparisons",tests)
    for n in (2,3,4):
        vals = [alternating(n,r) for r in range(4)]
        print("n",n,"model values rounded for display",*(f"{float(x):.9f}" for x in vals))
