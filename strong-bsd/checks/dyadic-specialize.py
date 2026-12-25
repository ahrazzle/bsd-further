"""Ordinary CM reduction proof for dyadic-specialize.md."""
from math import isqrt
from pathlib import Path
from runpy import run_path
import sys

functions=run_path(str(Path(__file__).with_name("dyadic-functions.py")))
Evaluator=functions["Evaluator"]
ell=239
prime_data=(
    (43265,22512,2378650369,-17265),
    (101053,25680,10871171209,138345),
    (-29887,32592,1955471233,59236),
    (-87235,69072,12380886409,-44968),
)


# (d, rotation, factor, target constant coefficient, torsion constant coefficient)
expected = {
    2378650369: (11,72,57,503957061,1351860373),
    10871171209: (7,120,203,10636235107,8949686037),
    1955471233: (5,24,182,910898427,1526973568),
    12380886409: (7,56,36,6511240802,1787356041),
}


class F:
    """F_p[T]/(T^16-d) with packed nonnegative coefficients."""
    @classmethod
    def field(cls,p):
        cls.p=p
        d=2
        while pow(d,(p-1)//2,p)!=p-1:
            d+=1
        cls.d=d
        cls.bits=(16*(1+d)*p*p).bit_length()
        cls.mask=(1<<cls.bits)-1
        cls.shift=16*cls.bits
        cls.limit=(1<<cls.shift)-1
        cls.one=F(1)
        cls.t=F(1<<cls.bits)

    def __init__(self,x):
        self.x=x

    @classmethod
    def normalize(cls,x):
        z=0
        for j in range(16):
            z+=((x&cls.mask)%cls.p)<<(j*cls.bits)
            x>>=cls.bits
            if not x:
                break
        assert x==0
        return F(z)

    def __add__(self,y):
        return F.normalize(self.x+(y.x if isinstance(y,F) else y%F.p))

    __radd__=__add__

    def __sub__(self,y):
        z=y.x if isinstance(y,F) else y%F.p
        # One copy of p in each slot prevents borrows.
        return F.normalize(self.x+F.p*(F.limit//F.mask)-z)

    def __neg__(self):
        return F.normalize(F.p*(F.limit//F.mask)-self.x)

    def __rsub__(self,y):
        return -self+y

    def __mul__(self,y):
        if not isinstance(y,F):
            return F.normalize(self.x*(y%F.p))
        z=self.x*y.x
        return F.normalize((z&F.limit)+F.d*(z>>F.shift))

    __rmul__=__mul__

    def __pow__(self,n,p=None):
        assert p is None or p==F.p
        if n==-1:
            assert self.x
            z=self**(F.p**16-2)
            assert z*self==1
            return z
        assert n>=0
        x,y=self,F.one
        while n:
            if n&1:
                y=y*x
            n>>=1
            if n:
                x=x*x
        return y

    def __eq__(self,y):
        if isinstance(y,F):
            return self.x==y.x
        return isinstance(y,int) and self.x==y%F.p

    def __bool__(self):
        return bool(self.x)

    def __mod__(self,p):
        assert p==F.p
        return self

    def coeffs(self):
        return [(self.x>>(j*F.bits))&F.mask for j in range(16)]


def root(x,p):
    """Tonelli-Shanks for the prime or extension field."""
    if not x:
        return x
    ext=isinstance(x,F)
    q=p**16 if ext else p
    d=F.t if ext else F.d
    odd=q-1
    s=0
    while not odd%2:
        s+=1
        odd//=2
    y=pow(x,(odd+1)//2,p)
    v=pow(x,odd,p)
    w=pow(d,odd,p)
    while v!=1:
        u=v
        for j in range(1,s):
            u=u*u%p
            if u==1:
                break
        else:
            return None
        z=pow(w,1<<(s-j-1),p)
        y=y*z%p
        w=z*z%p
        v=v*w%p
        s=j
    assert y*y%p==x
    return y


def add(P,Q,p,target):
    # Source y^2=x^3-x or target y^2+y=x^3+x^2-2x.
    if P is None:
        return Q
    if Q is None:
        return P
    x,y=P
    u,v=Q
    if x==u and (y+v+target)%p==0:
        return None
    if x==u:
        assert y==v
        h=(3*x*x+2*target*x-1-target)*pow(2*y+target,-1,p)%p
    else:
        h=(v-y)*pow(u-x,-1,p)%p
    z=(h*h-x-u-target)%p
    return z,(h*(x-z)-y-target)%p


def multiply(P,n,p,target):
    R=None
    while n:
        if n&1:
            R=add(P,R,p,target)
        n>>=1
        if n:
            P=add(P,P,p,target)
    return R


def rational_kernel(p,x):
    n=p+1-2*x
    assert n%389==0 and n%389**2!=0 and p%389!=1
    for u in range(2,500):
        y=root((u**3-u)%p,p)
        if y is None:
            continue
        P=multiply((u,y),n//389,p,0)
        if P is not None:
            break
    else:
        raise AssertionError("missing source point")
    R=P
    xs=[None]
    for _ in range(1,389):
        xs.append(F(R[0]))
        R=add(R,P,p,0)
    assert R is None
    return xs


def count_check(p,a):
    n=p+1-a
    assert a*a<=4*p
    primes=[]
    m=n
    i=2
    while i*i<=m:
        if not m%i:
            primes.append(i)
            while not m%i:
                m//=i
        i+=1
    if m>1:
        primes.append(m)
    for x in range(1,500):
        w=root((4*x**3+4*x*x-8*x+1)%p,p)
        if w is None:
            continue
        P=x,(w-1)*pow(2,-1,p)%p
        assert multiply(P,n,p,1) is None
        m=n
        for r in primes:
            while m%r==0 and multiply(P,m//r,p,1) is None:
                m//=r
        if m*m>16*p:
            return
    raise AssertionError("missing Hasse witness")


def descend(a,b,xs,r,p):
    # The next short quotient, using one batch inversion on its kernel.
    assert r**3+a*r+b==0
    h=3*r*r+a
    u=-3*r*r-4*h
    v=2*r**3-8*r*h
    factors=[x-r for x in xs[1:195]]
    partial=[F.one]
    for w in factors:
        partial.append(partial[-1]*w)
    inv=pow(partial[-1],-1,p)
    ys=[None]*389
    for j in range(194,0,-1):
        w=inv*partial[j-1]
        inv=inv*factors[j-1]
        assert w*factors[j-1]==1
        ys[j]=ys[389-j]=xs[j]+h*w
    assert inv==1
    z=-2*r
    assert z**3+u*z+v==0
    return u,v,ys,z


def source(p,x):
    a,b=F(p-1),F(0)
    xs=rational_kernel(p,x)
    r=F.one
    for j in range(8):
        a,b,xs,z=descend(a,b,xs,r,p)
        if j<7:
            d=root(-3*z*z-4*a,p)
            assert d is not None and d!=0
            r=(d-z)*pow(2,-1,p)
            assert r!=z
    return a,xs


def double(P):
    if P is None:
        return None
    x,y,z=P
    if not y:
        return None
    # Jacobian doubling on short target.
    b=y*y
    m=3*x*x-3024*z**4
    s=4*x*b
    X=m*m-2*s
    return X,m*(s-X)-8*b*b,2*y*z


def mixed(P,Q):
    if P is None:
        return Q[0],Q[1],F.one
    x,y,z=P
    h=Q[0]*z*z-x
    r=Q[1]*z**3-y
    if not h:
        return double(P) if not r else None
    u=h*h
    b=x*u
    c=h*u
    X=r*r-c-2*b
    return X,r*(b-X)-y*c,z*h


def scale(P,n):
    R=None
    for i in bin(n)[2:]:
        R=double(R)
        if i=="1":
            R=mixed(R,P)
    return R


def nonzero(p,a,P):
    n=p
    for _ in range(4):
        a=a*a-2*n
        n=n*n
    n=n+1-a
    assert n%ell**2==0 and n%ell**3!=0
    x,y=P
    Q=36*x+12,108*(2*y+1)
    assert Q[1]**2==Q[0]**3-3024*Q[0]+46224
    R=scale(Q,n//ell**2)
    assert R is not None and R[2]!=0
    inv=pow(R[2],-1,p)
    u,v=R[0]*inv**2,R[1]*inv**3
    assert v*v==u**3-3024*u+46224
    assert scale((u,v),ell) is None
    return u.coeffs()[0]


def check(row):
    x,y,p,a=row
    assert p==x*x+y*y and x%4==1 and y%32==16 and p%ell==1
    assert all(p%d for d in range(2,isqrt(p)+1))
    F.field(p)
    count_check(p,a)
    t=-10*pow(17,-1,256)%256
    s=0
    for j in range(128):
        if s==y*pow(x,-1,256)%256:
            break
        s=(s+t)*pow(1-s*t,-1,256)%256
    else:
        raise AssertionError("missing rotation")
    assert j%16==8
    e=j//8
    u,v=2,a%ell
    for _ in range(pow(e,-1,16)):
        u,v=v,(a*v-u)%ell
    assert (u**4-4*u*u+2)%ell==0
    print("prime, rotation, factor",p,j,u)
    A,xs=source(p,x)
    ev=Evaluator(p)
    P=ev.evaluate(A,xs)
    assert P is not None
    x0,u0=P[0].coeffs()[0],nonzero(p,a,P)
    assert (F.d,j,u,x0,u0)==expected[p]
    print("target and torsion check",x0,u0)
    return u


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    if len(sys.argv)>1:
        for j in sys.argv[1:]:
            check(prime_data[int(j)])
    else:
        assert {check(row) for row in prime_data}=={36,57,182,203}
