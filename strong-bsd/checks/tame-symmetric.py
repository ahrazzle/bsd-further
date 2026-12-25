"""Finite checks for tame-symmetric.md and tame-single.md."""
from itertools import product
from pathlib import Path
from runpy import run_path
from collections import Counter
from random import Random

smith=run_path(str(Path(__file__).with_name("tame-prescribed.py")))["smith"]


def e(x,y,p):
    return (x[0]*y[1]-x[1]*y[0])%p


def check_cocycle(p):
    v=list(product(range(p),repeat=2))
    for a,b,c,d in product(v,repeat=4):
        h=tuple((x+y)%p for x,y in zip(a,c))
        k=tuple((x+y)%p for x,y in zip(b,d))
        delta=(e(c,d,p)-e(h,k,p)+e(a,b,p))%p
        assert delta==(e(b,c,p)-e(a,d,p))%p
        # Top right block of the commutator, computed by four products
        # in the central extension. The three coordinates are x_i,x_j,k_ij.
        def times(x,y):
            a,b,t=x
            c,d,u=y
            return (tuple((i+j)%p for i,j in zip(a,c)),
                    tuple((i+j)%p for i,j in zip(b,d)),(t+u+e(a,d,p))%p)
        def inv(x):
            a,b,t=x
            return tuple(-z%p for z in a),tuple(-z%p for z in b),(e(a,b,p)-t)%p
        g=(a,b,2)
        h=(c,d,1)
        z=times(times(times(g,h),inv(g)),inv(h))
        assert z==((0,0),(0,0),(e(a,d,p)-e(c,b,p))%p)
    print(p**8,"cochain and commutator tests over",p)


def dot(a,b,n):
    return [[sum(x*y for x,y in zip(r,c))%n for c in zip(*b)] for r in a]


def add(a,b,n):
    return [[(x+y)%n for x,y in zip(r,s)] for r,s in zip(a,b)]


def test_models():
    rng=Random(8731)
    for p,a,r,ex in [(5,3,0,[1,1]),(7,2,2,[1,1,3,3]),(11,2,3,[]),
                     (11,3,1,[1,1,3,3,4,4])]:
        b=a+max(ex+[0])+2
        n=p**b
        d=r+len(ex)
        I=[[int(i==j) for j in range(d)] for i in range(d)]
        for _ in range(8):
            # Build U as a product of random invertible factors and the
            # indicated Smith diagonal, independently of the Euler products.
            U=[[I[i][j]*(p**ex[i] if i<len(ex) else 0) for j in range(d)]
                                                         for i in range(d)]
            for _ in range(4*d):
                i,j=rng.sample(range(d),2)
                V=[x[:] for x in I]
                V[i][j]=rng.randrange(n)
                U=dot(U,V,n) if rng.randrange(2) else dot(V,U,n)
            X=add(I,U,n)
            for m in range(a+1):
                W=add(X,[[n-x for x in z] for z in I],n)
                assert smith(W,p,b)==Counter([b]*r+[m+e for e in ex])
                Y=I
                for _ in range(p):
                    Y=dot(Y,X,n)
                X=Y
        print("Smith lengths checked",p,a,r,ex)


def two_plane():
    p=11
    sizes=Counter()
    for b,c,d in product(range(p),repeat=3):
        h=(b*d-c*c)%p
        if not h:
            continue
        # A0=J, B=[[b,c],[c,d]]. Z=-A0 B^{-1} modulo p.
        Z=[[c*pow(h,-1,p)%p,-b*pow(h,-1,p)%p],
           [d*pow(h,-1,p)%p,-c*pow(h,-1,p)%p]]
        h2=(Z[0][0]*Z[1][1]-Z[0][1]*Z[1][0])%p
        assert h2==pow(h,-1,p) and (Z[0][0]+Z[1][1])%p==0
        sizes[pow(-h2,(p-1)//2,p)]+=1
    assert set(sizes)=={1,p-1}
    print("Symmetric matrices giving split and nonsplit actions",sizes[1],sizes[p-1])


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    check_cocycle(3)
    test_models()
    two_plane()
