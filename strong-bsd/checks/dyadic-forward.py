"""Exact checks for dyadic-forward.md."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from math import comb, factorial, isqrt
from pathlib import Path
from runpy import run_path

unit = run_path(str(Path(__file__).with_name("dyadic-combined.py")))
mul,norm,dot,det = (unit[k] for k in ("mul","norm","dot","det"))


def positive(p,depth=0):
    if min(p)>=0:
        return 1
    if depth>=26:
        raise AssertionError(depth)
    a,b=[p[0]],[p[-1]]
    for i in range(1,len(p)):
        p=[x+y for x,y in zip(p,p[1:])]
        a.append(p[0])
        b.append(p[-1])
    a=[v<<(len(a)-1-i) for i,v in enumerate(a)]
    b=[v<<(len(b)-1-i) for i,v in enumerate(b)][::-1]
    return positive(a,depth+1)+positive(b,depth+1)


def multiply(p,q):
    y=[0]*(len(p)+len(q)-1)
    for i,v in enumerate(p):
        for j,w in enumerate(q):
            y[i+j]+=v*w
    return y


def majorant():
    c=[-4523,-3910,-2392,-1530,-485,108,995,1201,2005,2257,2693,2659,2761,1840,1498]
    c=[101*v for v in c]
    den=100000
    # Chebyshev U_{j-1}(x)^2 as polynomial in y=x^2.
    def square(j):
        p=[0]*j
        for k in range((j-1)//2+1):
            m=j-1-2*k
            p[m]=(-1)**k*comb(m+k,k)*(1<<m)
        return multiply(p,p)[::2]
    P=[0]*len(c)
    mean=Q(0)
    for k,w in enumerate(c,1):
        for i,x in enumerate(square(k)):
            P[i]+=w*x
        mean+=w*(Q(1,2)-Q(1+int(k>2)-int(k==2),1<<(k+2)))
    value=sum(w*Q(9,8)**i for i,w in enumerate(P))
    assert mean/den+2 < Q(5381,1000) and value>0
    print("majorant",mean/den+2)
    for n in range(31,35):
        z=square(n)
        v=multiply(z,[1,-1]);v[0]+=1
        W=multiply(v,P)
        for i,x in enumerate(z):
            W[i]-=2*den*x
        d=len(W)-1
        scale=factorial(d)
        b=[sum(W[k]*comb(j,k)*(scale//comb(d,k)) for k in range(j+1)) for j in range(d+1)]
        print("index, leaves",n,positive(b))


def norm_test(targets):
    vertices=unit["bound"](0,Q(1477,1000))
    caps=[20,18,14,15]
    k=2*(Q(1,2)+Q(693,1000)*Q(27,32))
    assert (2*k)**4*min(targets)**2 > 32*135**4
    for a,b,c,d,h in vertices:
        G=[[a,b,c,d],[b,2*a+c,b+d,c],[c,b+d,2*a,b-d],[d,c,b-d,2*a-c]]
        for i,cap in enumerate(caps):
            minor=det([row[:i]+row[i+1:] for row in G[:i]+G[i+1:]])
            assert 135*h*minor < (cap+1)**2*det(G)
    counts={p:0 for p in targets}
    for v in product(range(caps[0]+1),*(range(-n,n+1) for n in caps[1:])):
        p=abs(norm(v))
        if p in counts:
            counts[p]+=1
            w=(*mul(v,v),-135)
            assert all(dot(w,q)>0 for q in vertices)
    assert all(counts.values())
    print("norm counts",sorted(counts.items()))


def spectral(a,p):
    h=0
    while (4 << (2*(h+3))) < p**3:
        h+=1
    assert h>=1 and (4 << (2*(h+2))) < p**3
    return edge_bound(a,h)


@lru_cache(None)
def edge_bound(a,h):
    z=Q(1)
    for n in range(a-8):
        m=(n+h-1)//h
        v=1 if n<=h else (1+m*Q(708,1000))**2
        if h>=15 and 31<=n<=34:
            v=Q(5381,1000)
        z=(z+v)/2
    return z


def trace(p):
    v=[-1]*p
    v[0]=0
    for i in range(1,p):
        v[i*i%p]=1
    return -sum(v[(4*x*(x*x+x-2)+1)%p] for x in range(p))


def check():
    assert Q(471881,10**6)*Q(4164,1000)<Q(1965,1000)
    assert (Q(471881,10**6)*(16-Q(4164,1000))
            +Q(13800,10**6)*Q(945000,303)
            +Q(26,10**6)+1)<50
    assert Q(1965,1000)*43+50<135 and Q(708,1000)**2>Q(1,2)
    candidates=[]
    traces={}
    for a in range(43,58):
        top=((Q(1965,1000)*a+50)/Q(1477,1000))**2
        for p in range(239,int(top)+1,32):
            if any(p%d==0 for d in range(2,isqrt(p)+1)):
                continue
            z=spectral(a,p)

            def excluded(m):
                f=Q(2,p-1)+Q(1,p**m)
                return 2**a*(1-f)>12480*(p-1)*p*p*f*(1+z)

            if excluded(1):
                continue
            if p not in traces:
                traces[p]=trace(p)
            if (traces[p]**2-1)%p and excluded(2):
                continue
            candidates.append((a,p))
    print("traces",sorted(traces.items()))
    print("remaining",candidates)
    assert candidates==[(43,p) for p in (7727,7759,7823,7919,7951,8111)]
    norm_test({p for a,p in candidates})


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    majorant()
    check()
