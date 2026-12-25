"""Finite checks for the low-height exclusion over the degree-eight subfield."""
from fractions import Fraction as F
from math import factorial,isqrt
from pathlib import Path
from runpy import run_path

sat=run_path(str(Path(__file__).with_name("dyadic-saturation.py")))
one,t,alpha,add,times,evaluate,sq=[sat[n] for n in ("one","t","alpha","add","times","evaluate","sq")]


def boxes(a=0,b=0,m=1):
    # Complex box of radius 1/m in each coordinate, center (a+bi)/m.
    # Integer real and imaginary parts after clearing the denominator m^4.
    c,d=a*a-b*b,2*a*b
    e,f=a*c-b*d,a*d+b*c
    g,h=c*c-d*d,2*c*d
    x=m**4+4*c*m*m-2*e*m+3*g
    y=4*d*m*m-2*f*m+3*h
    u=4*a*m**3+4*c*m*m-8*e*m+g
    v=4*b*m**3+4*d*m*m-8*f*m+h
    if 25*max(x*x+y*y,u*u+v*v)>=(4*m+600)**2*m**6:
        return 1,m
    assert m<8192
    result=[boxes(2*a+i,2*b+j,2*m) for i in (-1,1) for j in (-1,1)]
    return sum(n for n,_ in result),max(s for _,s in result)


def square4(a,b,c,d):
    return (a*a-4*b*d-2*c*c,2*a*b-4*c*d,2*a*c+b*b-2*d*d,2*a*d+2*b*c)


def small_norm(t):
    a,b,c,d=square4(*t[::2])
    j,k,l,m=square4(*t[1::2])
    a,b,c,d=a+2*m,b-j,c-k,d-l
    return (a*a-2*c*c+4*b*d)**2+2*(2*a*c-b*b+2*d*d)**2


weights=(100,118,141,168,200,237,282,336)


def numerators(x=(),bound=3300):
    j=len(x)
    if j==8:
        if small_norm(x)<=55:
            yield x
        return
    a=weights[j]
    m=isqrt(bound//a)
    for k in range(-m,m+1):
        yield from numerators(x+(k,),bound-a*k*k)


def denominators():
    powers=[one]
    for j in range(5):
        powers.append(times(t,powers[-1]))
    return powers+[times(w,sq(add(one,tuple(c*i for i in t)))) for c in (1,-1) for w in powers[:3]]


def check_short():
    assert all(a**4<=100**4*2**j for j,a in enumerate(weights))
    vs=denominators()
    us=list(numerators())
    assert (len(us),len(vs))==(1205,12)
    assert all(sat["norm"](u)==small_norm(u) for u in us)
    print(len(us),"numerators and",len(vs),"denominators")
    pairs=[(u,v) for u in us for v in vs]
    count=0
    for p in sat["prime_list"](1000):
        if p==2:
            continue
        for r in range(1,p):
            if (r**8+2)%p:
                continue
            count+=1
            a=evaluate(alpha,r,p)
            X={z:evaluate(z,r,p) for z in set(z for t in pairs for z in t)}
            squares={i*i%p for i in range(p)}
            def good(u,v):
                return a*v*(4*u**3+4*u*u*v-8*u*v*v+v**3)%p in squares
            pairs=[(u,v) for u,v in pairs if good(X[u],X[v])]
            if count%10==0 or not pairs:
                print(count,"tests through",(p,r),len(pairs),"remaining pairs")
            if not pairs:
                assert (p,r,count)==(131,22,17)
                return
    assert not pairs, pairs[:2]


def derivative():
    octic=run_path(str(Path(__file__).with_name("dyadic-octic.py")))
    sums=octic["block_sums"](16,2**19,2**22)
    e=F(271,100)
    middle=sum(F(4*314*v,k*16*1970)/e**k for k,v in sums.items())
    assert (min(sums),max(sums),sum(sums.values()))==(7,20,1179108)
    assert middle<F(1,2)
    assert 314**2*2**22>20**2*16**2*389*10000
    assert e**5>2**7 and 2*F(19,18)**3/e**8<F(1,100)
    tail=8*2048*18**3/e**20 * F(100,99)
    assert tail<F(1,4)
    assert middle+tail<2
    print("Middle below 1/2, remaining tail below 1/4.")


def rational_bounds():
    lo=F(271,100)
    hi=F(272,100)
    s=sum(F(1,factorial(j)) for j in range(7))
    assert lo<s<s+F(1,5040)*F(8,7)<hi
    assert hi**4<55 and F(5,4)**10<lo**3
    assert lo**3>17 and lo**3>5
    # Q bound for each denominator and the 0.4 lower bound.
    assert F(119,100)**4>2 and F(11,10)**8>2
    for k in (0,1,2,3,4,5):
        assert F(119,100)**k*(1+(F(55,2**k)-1)/4)<33
    assert F(21,10)**4<20 and 1+4*F(119,100)+F(119,100)**2<F(73,10)
    for k in (0,1,2):
        assert F(119,100)**k*(F(73,10)+5*(F(55,9*2**k)-1))<33
    assert F(1,2)-F(1,10)==F(2,5)
    assert 2*22/F(2,5)**2==275


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    rational_bounds()
    assert boxes()==(65026,4096)
    print("65,026 terminal boxes passed.")
    check_short()
    derivative()
