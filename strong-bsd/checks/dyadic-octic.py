"""Exact height exclusion and two-part tail estimate for dyadic-octic.md."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import isqrt, factorial


def norm(t):
    a,b,c,d=t
    return (a*a-2*c*c+4*b*d)**2+2*(2*a*c-b*b+2*d*d)**2


def denominator(u,v):
    return 4*u**3*v+4*u**2*v**2-8*u*v**3+v**4


def search():
    # Keep the superset with Q <= 44 after replacing sqrt(2) by 7/5.
    S=[t for t in product(range(-6,7),repeat=4)
       if 5*(t[0]**2+2*t[2]**2)+7*(t[1]**2+2*t[3]**2)<=220
       and norm(t)<=22**2]
    n=len(S)
    # One bit per numerator. A common sign makes the denominator positive
    # in lexicographic order. The square condition is imposed modulo (p,s-t).
    V={i:(1<<n)-1 for i,v in enumerate(S) if v>(0,0,0,0)}
    assert n==1553 and n*len(V)==1205128
    print(n,"coordinates,",n*len(V),"pairs")
    tests=0
    for p in range(3,108,2):
        if any(p%q==0 for q in range(3,isqrt(p)+1,2)):
            continue
        for t in range(p):
            if (t**4+2)%p:
                continue
            tests+=1
            X=[(a+b*t+c*t*t+d*t**3)%p for a,b,c,d in S]
            groups=[0]*p
            for i,r in enumerate(X):
                groups[r]|=1<<i
            squares={i*i%p for i in range(p)}
            masks=[sum(groups[u] for u in range(p)
                       if t*denominator(u,v)%p in squares) for v in range(p)]
            V={i:m&masks[X[i]] for i,m in V.items() if m&masks[X[i]]}
            if tests in (10,20) or not V:
                print(tests,"tests, last",(p,t),sum(m.bit_count() for m in V.values()),"pairs")
            if not V:
                break
        if not V:
            break
    assert not V and tests==23


def block_sums(step,lower,upper):
    theta=defaultdict(int)
    for x in range(1,isqrt(upper)+1,2):
        for y in range(0,isqrt(upper-x*x)+1,step):
            theta[x*x+y*y]+=(1 if not y else -2 if y%(2*step) else 2)
    # Number of positive divisors for each odd index.
    divs=bytearray(upper+1)
    for k in range(1,isqrt(upper)+1,2):
        divs[k*k]+=1
        for j in range(k*k+2*k,upper+1,2*k):
            divs[j]+=2
    sums=defaultdict(int)
    for u,v in theta.items():
        if not v:
            continue
        for d in range(1,isqrt(upper//u)+1,2):
            n=d*d*u
            if n<=lower or d%389==0:
                continue
            k=isqrt(314**2*n//(step**2*389*10000))
            sums[k]+=abs(v)*divs[u]
    return sums


def bounds():
    e=F(271,100)
    emax=F(272,100)
    assert e<sum(F(1,factorial(i)) for i in range(7))
    assert sum(F(1,factorial(i)) for i in range(7))+F(1,5040)*F(8,7)<emax
    assert emax**6*25<22**3
    assert 197**2<38900 and 314**2*2**20>20**2*8**2*389*10000
    sums=block_sums(8,2**17,2**20)
    assert min(sums)==7 and max(sums)==20 and sum(sums.values())==388635
    middle=sum(F(4*314*v,k*8*1970)/e**k for k,v in sums.items())
    assert middle<F(1,2)
    # 1 + 21 log(2) < 16. Each successive block costs < 1/100 of its predecessor.
    assert e**5>2**7 and 2*F(17,16)**3/e**8<F(1,100)
    assert 8*1024*16**3/e**20 * F(100,99)<F(1,10)
    assert (16+F(1,2)+F(1,10))/9<2 and 16*2*4<3*7**2
    print("Middle below 1/2, remaining tail below 1/10, height below 2.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    search()
    bounds()
