"""Finite rational identities for rational-torsor-mean.md. No global torsor count."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import factorial, log, prod
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
here = Path(__file__).resolve().parent
scales = run_path(str(here/"rational-torsor-scale.py"))
coset = run_path(str(here/"incidence-character-pencil-modular-coset-check.py"))
add, mul, data = (coset[k] for k in ("add","mul","data"))
P1,P2,torsion = (coset[k] for k in ("P","Q0","TORSION"))


def normalizations():
    for r in range(1,18):
        k,l = max(6,r+1),r//2
        if r%2:
            b = prod(Q(2*j+1,2) for j in range(k+l+1))/factorial(k)
            m = k+l+1
            assert b == Q(factorial(2*m),4**m*factorial(m)*factorial(k))
        else:
            b = prod(range(k+1,k+l+1))
            assert b == Q(factorial(k+l),factorial(k))
        if r==2:
            assert b==7
    # Monic cubics x^3 + b x^2 + c x + e. The numerator of W is monic.
    # Test a finite pole on the bounded oval and the pole count if connected.
    for b,c,e,a,h in [(0,1,0,-2,1),(-27,170,0,5,2)]:
        f = lambda x: x**3+b*x*x+c*x+e
        assert f(a)!=0
        assert int(f(a)>0)==h-1
        numerator = lambda x: (x-a)*(3*x*x+2*b*x+c)-2*f(x)
        assert Q(numerator(a),f(a)) == -2
        signed = [Q(1,h)] + ([Q(-1,2*h)*(-2)] if h==2 else [])
        assert all(v*h==1 for v in signed)
        for x in range(-30,31):
            assert numerator(x)==x**3-3*a*x*x-(2*a*b+c)*x-a*c-2*e


def cutoff(h):
    assert h>=1
    j = h.bit_length()-1
    v = j*sum((Q(1,i*2**i) for i in range(1,j+1)),Q(0))
    assert Q(j,2)<=v and 2**j<=h<2**(j+1)
    assert 0<=log(h)-float(v)<2
    return v


def values(P):
    S,T0 = (10,0),(0,0)
    P2 = add(P,P)
    h1,h0 = (data(add(P2,T))[1] for T in (S,T0))
    w = Q(h1,h0)
    a,b,bad,h = data(P)
    assert h==h1 and 1190%bad==0
    assert 171*h1*bad >= 70*(a*a+b**4)
    if P is None:
        assert w==1
    else:
        x,y = map(Q,P)
        assert w==(x*x-20*x+170)/abs(x*x-170)
        if x!=10:
            u = y/(x-10)
            du = 3*x*x-54*x+170
            du = (du*(x-10)-2*y*y)/(x-10)**2
            assert w == abs(du)/(u*u+17)
    return cutoff(h1)/2,w


def check_quotients():
    # Finite group size models. J/I is the excess localization at level M.
    checks = 0
    for n in (1,2,3):
        for N in range(1,26):
            for I in range(1,N+1):
                if N%I:
                    continue
                for J in range(I,N+1,I):
                    if N%J:
                        continue
                    xM = 3 if J==I else 2**(10*n+1)
                    W = xM*(N//J)
                    err = abs(Q(1,I*W)-Q(1,xM*N))
                    assert err<=Q(1,2**(10*n)) and (err==0)==(J==I)
                    checks += 1
    print("finite localization models",checks)


def box():
    points = []
    for i,j in product(range(-2,3),repeat=2):
        R = add(mul(i,P1),mul(j,P2))
        orbit = [add(R,T) for T in torsion]
        assert len({values(P) for P in orbit})==1
        points.extend(orbit)
    assert len(set(points))==100
    print("points with denominator ratios",len(points))
    return points


def pairs(points,n):
    t = 8**n
    D = scales["weights"](n,2)
    # Use a toy positive integer in the torsor slot. It need not be a torsor order.
    coeff = {d:d*D[d]/(1+d%3) for d in range(1,len(D))}
    b,w = {},{}
    for P in points:
        H0,w[P] = values(P)
        b[P] = 7*max(Q(0),1-H0/t)**6
    diff = {}
    for P,R in product(points,repeat=2):
        minus = None if R is None else (R[0],-R[1])
        delta = add(P,minus)
        diff[P,R] = data(delta)[1]
        assert (diff[P,R]==0)==(P==R)
    direct = sum(
        b[P]*w[P]*b[R]*sum(c for d,c in coeff.items() if diff[P,R]%d==0)
        for P,R in product(points,repeat=2))
    grouped = Q(0)
    for d,c in coeff.items():
        classes = defaultdict(list)
        for P in points:
            rep = next((R for R in classes if diff[P,R]%d==0),P)
            classes[rep].append(P)
        assert all((diff[P,R]%d==0)==(R in C)
                   for C in classes.values() for P in C for R in points)
        grouped += c*sum(sum(b[P]*w[P] for P in C)*sum(b[R] for R in C)
                         for C in classes.values())
    assert direct==grouped
    print("level",n,"pairs",len(diff),"largest tested modulus",max(coeff),
          "test value",float(direct/t**2))


if __name__=="__main__":
    normalizations()
    check_quotients()
    pts = box()
    for n in (1,2):
        pairs(pts,n)
