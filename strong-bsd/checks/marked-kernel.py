"""Finite local checks for the prime logarithm criterion at conductor 19040."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod

I = (2,5,17)
P,Qset = (13,19),(31,37)
S = (7,)+P+Qset
N = 19040


def chi(l):
    return (0,1,-1)[l%3]


def val(n,l):
    s = 0
    while n%l == 0:
        s += 1
        n //= l
    return s


def pair(l,a,d):
    """The two local densities from the probability formula, including the tail."""
    w = a+d
    if w < 0:
        return Q(0),Q(0)
    c = chi(l)

    def r(j):
        return sum(c**k for k in range(j+1))

    def e(m):
        z = r(min(w,a)-m)
        if a == w:
            # Sum c^(k-m)/phi(l^(k-a)) from k=max(a+1,m) onwards.
            k = max(a+1,m)
            z += Q(c**(k-m), (l-1)*l**(k-a-1))/(1-Q(c,l))
        return z

    if l in P+Qset:
        x,y = (l,1) if l in P else (1,l)
        return ((r(w)-x*r(w-1))*(e(0)-y*e(1)),
                (r(w)-y*r(w-1))*(e(0)-x*e(1)))
    b = val(N,l)
    return r(w)*e(b), r(w-b)*e(0)


def rank(rows):
    pivots = {}
    for row in rows:
        row = list(map(Q,row))
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in pivots:
                pivots[j] = [x/row[j] for x in row]
                break
            row = [x-row[j]*y for x,y in zip(row,pivots[j])]
    return len(pivots)


def check_local():
    count = 0
    for l,a,d in product(I,range(13),range(-13,10)):
        c = Q(l,l*l-1)
        if l == 2 and a < 4:
            if a%2:
                expected = (0,0)
            else:
                expected = (c/2**(4-a) if d == 0 else 0, int(d%2 and d>=5-a))
        elif d>0 and d%2:
            expected = (a%2,1-a%2)
        elif d == 0:
            expected = (c*(1-a%2),c*(a%2))
        else:
            expected = (0,0)
        assert pair(l,a,d) == expected
        count += 1
    for l in S:
        for top in range(9):
            rows = []
            for d in range(-top-1,5):
                z = [pair(l,a,d) for a in range(top+1)]
                assert len({x-y for x,y in z}) == 1
                rows.append([x for x,y in z]+[y for x,y in z])
            assert rank(rows) == top+2
    print(count,"inert entries and",len(S)*9,"split systems verified.")


def criterion(coeff,p):
    """The arrays in section 1, with exact grouping of exponents."""
    D = defaultdict(int)
    L = defaultdict(int)
    for n,x in coeff.items():
        s,u,v = [val(n,l) for l in I]
        m = n//(2**s*5**u*17**v)
        if s >= 4:
            D[(s%2,u%2,v%2),m] += x
        elif s%2 == 0:
            L[(s,u%2,v%2),m] += x
    if p == 2:
        for ((s,u,v),m),x in L.items():
            D[(0,u,v),m] += Q(x,2**(4-s))
    elif any(L.values()):
        return False
    lines = defaultdict(int)
    for (bits,m),x in D.items():
        if x + D.get((tuple(1-b for b in bits),m),0):
            return False
        for l in S:
            lines[bits,l,m//l**val(m,l)] += x
    return not any(lines.values())


def examples():
    assert not any(criterion({1:1,5:1},p) for p in I)
    assert [criterion({1:4,4:-1},p) for p in I] == [True,False,False]
    coeff = {16:1,2720:-1}
    for l in S:
        coeff.update({n*l:-x for n,x in coeff.items()})
    assert len(coeff) == 64 and all(criterion(coeff,p) for p in I)
    # Dropping just one split difference violates the condition on its line.
    for l in S:
        damaged = {n:x for n,x in coeff.items() if n%l}
        assert not any(criterion(damaged,p) for p in I)
    print("Two low-index tests and six complementary parity tests verified.")


def norm_series(bound):
    r = [0]*(bound+1)
    for t in range(1,bound+1):
        c = chi(t)
        if c:
            for j in range(t,bound+1,t):
                r[j] += c
    return r


def expand(r,scale,factors,n):
    a = r[:n//scale+1]
    for l,alpha in factors:
        for i in range((len(a)-1)//l,0,-1):
            a[l*i] -= alpha*a[i]
    return [(scale*i,x) for i,x in enumerate(a) if x]


def theta_product(r,h,d,e,step,n):
    # Put the h-dilated series first. At step 0 take U_d by moving
    # d to the other series. Each next step exchanges one split factor.
    left,right = h,1
    if e^(step>=0):
        left *= d
    else:
        right *= d
    if e^(step>=1):
        left *= 7
    else:
        right *= 7
    first,second = [],[]
    for j,l in enumerate(S[1:],2):
        a,b = (l,1) if l in P else (1,l)
        if e^(step>=j):
            a,b = b,a
        first.append((l,a))
        second.append((l,b))
    x = expand(r,left,first,n)
    y = expand(r,right,second,n)
    z = [0]*(n+1)
    for i,a in x:
        for j,b in y:
            if i+j>n:
                break
            z[i+j] += a*b
    return z


def check_series():
    h = 11
    size = 768
    r = norm_series(5*17*size)
    moves = 0
    for p,e in product(I,range(2)):
        d = prod(l for l in I if l!=p)

        def z(step,n):
            return theta_product(r,h,d,e,step,n)

        assert z(-1,d*size)[::d] == z(0,size)
        for j,l in enumerate(S,1):
            x,y = z(j-1,l*size),z(j,l*size)
            g = [u-v for u,v in zip(x,y)]
            assert g[::l] == g[:size+1]
            moves += 1
        assert z(len(S),size) == theta_product(r,h,d,1-e,-1,size)
    print("Six inert transfers and",moves,"split moves through index",size)


if __name__ == "__main__":
    check_local()
    examples()
    check_series()
