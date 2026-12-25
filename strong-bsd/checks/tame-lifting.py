"""Finite module checks for tame-lifting.md."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from random import Random
from runpy import run_path

lib=run_path(str(Path(__file__).with_name("tame-prescribed.py")))
positions,project,smith=(lib[k] for k in ("positions","project","smith"))


def matrix(p,a,r,exponents,extra,rng):
    """Change the skew-Hermitian form over the top group ring."""
    n=p**a
    c=a+max([0]+exponents)
    d=len(extra)+r+2*len(exponents)
    w=[[[0]*n for _ in range(d)] for _ in range(d)]
    for i in range(0,len(extra),2):
        assert extra[i]==extra[i+1]
        w[i][i+1][0]=1
        w[i+1][i][0]=-1
    for j,e in enumerate(exponents):
        k=len(extra)+r+2*j
        w[k][k+1][0]=p**e
        w[k+1][k][0]=-p**e
    # Random errors in the augmentation ideal of the detector block.
    # The same full-inertia block specializes to its augmentation at all levels.
    mod=p**(3*c)
    for j in range(len(extra),d):
        for i in range(j,d):
            k=rng.randrange(n)
            b=rng.randrange(mod)
            w[i][j][k]+=b
            w[i][j][0]-=b
            w[j][i][-k]-=b
            w[j][i][0]+=b
    # Add a group-ring multiple of an earlier column to a later column,
    # with the corresponding conjugate row operation.
    for _ in range(3*d):
        i,j=sorted(rng.sample(range(d),2))
        b=rng.randrange(mod)
        k=rng.randrange(n)
        if i<len(extra):
            b*=p
        for h in range(d):
            w[h][j]=[(x+b*w[h][i][u-k])%mod for u,x in enumerate(w[h][j])]
        for h in range(d):
            w[j][h]=[(x+b*w[i][h][(u+k)%n])%mod for u,x in enumerate(w[j][h])]
    assert all((w[i][j][h]+w[j][i][-h])%mod==0
               for h in range(n) for i in range(d) for j in range(d))
    return w,c


def maps(p,m,n,t,old,a,e,rng):
    # One plane at each position. Old planes have just one position.
    def layer(k):
        h=e+k if old else max(0,k+t-a)
        return h,1 if old else p**(k-h)
    u,b=layer(m)
    v,c=layer(n)
    s=p**(v-u)
    x=[[rng.randrange(p**u) for _ in range(2)] for _ in range(b)]
    y=[[rng.randrange(p**v) for _ in range(2)] for _ in range(c)]
    def res(x):
        return [[s*j for j in x[i%b]] for i in range(c)]
    def cor(y):
        return [[sum(z[k] for z in y[i::b])%p**u for k in (0,1)] for i in range(b)]
    def pair(x,y,h):
        return sum(F(a*d-b*c,p**h) for (a,b),(c,d) in zip(x,y,strict=True))%1
    assert pair(res(x),y,v)==pair(x,cor(y),u)
    assert cor(res(x))==[[p**(n-m)*z%p**u for z in row] for row in x]
    assert res(cor(y))==[[(s*sum(z[k] for z in y[i%b::b]))%p**v for k in (0,1)]
                          for i in range(c)]


def test(p,a,r,exponents,extra,seed):
    rng=Random(seed)
    w,c=matrix(p,a,r,exponents,extra,rng)
    t=extra+[a]*(r+2*len(exponents))
    for m in range(a+1):
        pts=positions(p,a,t,m)
        graph=project(w,pts,p**m,p**(2*c))
        expected=Counter({2*c:r})
        expected.update([e+m for e in exponents for _ in range(2)])
        for k in extra:
            h=max(0,k+m-a)
            expected[h]+=p**(m-h)
        assert smith(graph,p,2*c)==expected
        order=sum(d*z for d,z in expected.items() if d<2*c)
        change=order-2*sum(exponents)
        assert change==sum(2*len(exponents)+sum(p**(a-k) for k in extra if k+j>a)
                           for j in range(1,m+1))
        for l in range(m+1):
            for e in exponents:
                maps(p,l,m,a,True,a,e,rng)
            for k in extra[::2]:
                maps(p,l,m,k,False,a,0,rng)
    return order


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    for data in [(3,3,1,[1,3],[1,1,2,2,3,3]),
                 (5,2,0,[2,4],[1,1]),(7,1,3,[1],[1,1]),
                 (11,2,0,[1],[]),(11,2,2,[1,1],[1,1,2,2])]:
        for seed in range(4):
            order=test(*data,seed)
        print(data,"top length",order)
