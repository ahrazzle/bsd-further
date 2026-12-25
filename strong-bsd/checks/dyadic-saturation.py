"""An explicit point, its translates, heights and saturation over a degree-16 field."""
from fractions import Fraction as F
from math import gcd, lcm, isqrt
from itertools import permutations


def vector(*coefficients):
    assert len(coefficients)<=8
    return coefficients+(0,)*(8-len(coefficients))


one=vector(1)
zero=vector()
t=vector(0,1)


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def scale(x,n):
    return tuple(a*n for a in x)


def minus(x,y):
    return tuple(a-b for a,b in zip(x,y))


def times(x,y):
    z=[0]*15
    for i,a in enumerate(x):
        if a:
            for j,b in enumerate(y):
                if b:
                    z[i+j]+=a*b
    for i in range(8,15):
        z[i-8]-=2*z[i]
    return tuple(z[:8])


def inv(x):
    r=one
    for m in (1,2,4):
        y=tuple(-a if j&m else a for j,a in enumerate(x))
        r=times(r,y)
        x=times(x,y)
    assert x==scale(one,x[0]) and x[0]
    return scale(r,F(1,x[0]))


def sq(x):
    return times(x,x)


alpha=vector(0,1,0,0,0,-1,0,1)
beta=(scale(vector(2,0,1,0,1),F(1,2)),scale(vector(0,0,1,0,1,0,1),F(1,2)))


def product(x,y):
    a,b=x
    c,d=y
    return minus(times(a,c),times(b,d)),add(times(a,d),times(b,c))


def rho0(x):
    # t maps to -(1+i)t^5/2. The real and imaginary parts refer to i over Q(t).
    w=scale(vector(0,0,0,0,0,1),F(-1,2))
    a,b=zero,zero
    for c in reversed(x):
        a,b=product((a,b),(w,w))
        a=add(a,scale(one,c))
    return a,b


def rho(v):
    a,b=rho0(v[0])
    c,d=rho0(v[1])
    return minus(a,d),add(b,c)


def fields():
    assert norm(alpha)==2
    assert product(product(beta,beta),(alpha,zero))==rho0(alpha)
    a,b=(t,zero),(one,zero)
    for _ in range(8):
        a,b=rho(a),product(rho(b),beta)
    assert a==(t,zero) and b==(scale(one,-1),zero)
    # On sqrt(alpha) the multiplier for d*rho is d(beta).
    a,b=rho((beta[0],scale(beta[1],-1)))
    assert product((a,scale(b,-1)),(beta[0],scale(beta[1],-1)))==(one,zero)
    print("Cyclic lift and involution verified.")


def check(P):
    x,z=P
    rhs=add(times(x,add(times(x,add(scale(x,4),scale(one,4))),scale(one,-8))),one)
    assert times(alpha,sq(z))==rhs
    return P


def chord(x,z,s,total):
    X=minus(minus(scale(times(alpha,sq(s)),F(1,4)),one),total)
    Z=minus(times(s,minus(x,X)),z)
    return check((X,Z))


def point_sum(P,Q):
    x,z=P
    y,w=Q
    s=times(minus(w,z),inv(minus(y,x)))
    return chord(x,z,s,add(x,y))


def translate(P):
    a,b=rho0(P[0])
    c,d=product(beta,rho0(P[1]))
    return chord(a,c,times(d,inv(b)),scale(a,2))


def points():
    x=scale(vector(-28474,-2633,29096,-14996,-13378,21511,-5155,-17348),F(1,2178))
    z=scale(vector(3206758,-8256934,4206148,5116460,-6216344,701597,5013364,-4151566),F(1,71874))
    L=[check((x,z))]
    for _ in range(3):
        L.append(translate(L[-1]))
    return L


def norm(x):
    for m in (1,2,4):
        x=times(x,tuple(-a if j&m else a for j,a in enumerate(x)))
    assert x==scale(one,x[0])
    return x[0]


def coefficients(u,v):
    # Interpolate norm(Z*v-u) at 0,...,8 in the binomial basis.
    a=[norm(minus(scale(v,i),u)) for i in range(9)]
    c=[F(0)]*9
    b=[F(1)]
    for j in range(9):
        for i,x in enumerate(b):
            c[i]+=a[0]*x
        a=[w-x for x,w in zip(a,a[1:])]
        b=[(x-j*y)/(j+1) for x,y in zip([0]+b,b+[0])]
    assert all(x.denominator==1 for x in c)
    d=gcd(*map(int,c))
    return [int(x)//d for x in c]


def duplicate(P):
    x,y=P
    xx,xy,yy=sq(x),times(x,y),sq(y)
    a=add(sq(xx),times(yy,add(add(scale(xx,4),scale(xy,-2)),scale(yy,3))))
    b=add(times(xy,add(scale(xx,4),scale(yy,-8))),times(yy,add(scale(xx,4),yy)))
    d=gcd(*a,*b)
    return tuple(z//d for z in a),tuple(z//d for z in b)


def height(P,k=3):
    x=P[0]
    d=lcm(*(a.denominator for a in x))
    u,v=tuple(int(a*d) for a in x),scale(one,d)
    for _ in range(k):
        u,v=duplicate((u,v))
    c=coefficients(u,v)
    m=max(map(abs,c)).bit_length()
    # 2^(m-1)/256 <= Mahler measure <= 16*2^m.
    lo=F(693147180559,10**12)
    hi=lo+F(1,10**12)
    return ((m-9)*lo/8-1)/4**k,((m+4)*hi/8+1)/4**k


def plus(X,Y):
    return X[0]+Y[0],X[1]+Y[1]


def mul(X,Y):
    z=[x*y for x in X for y in Y]
    return min(z),max(z)


def mult(X,b):
    return mul(X,(b,b))


def gram_interval(L,k=3):
    a=height(L[0],k)
    c=height(L[1],k)
    e=plus(mult(c,4),mult(a,-2))
    b=mult(plus(height(point_sum(L[0],L[1]),k),mult(plus(a,c),-1)),F(1,2))
    d=mult(plus(height(point_sum(L[1],L[2]),k),mult(plus(c,e),-1)),F(1,2))
    j=plus(c,mult(a,-2))
    l=plus(d,mult(b,-3))
    m=plus(d,mult(b,-2))
    n=plus(mult(b,4),mult(d,-1))
    return [[a,b,j,l],[b,c,m,j],[j,m,mult(a,2),n],
            [l,j,n,plus(mult(a,4),mult(c,-1))]]


def determinant(G):
    S=(0,0)
    for p in permutations(range(4)):
        sg=(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
        v=(sg,sg)
        for i,j in enumerate(p):
            v=mul(v,G[i][j])
        S=plus(S,v)
    return S


def prime_list(n):
    primes=[]
    for p in range(2,n+1):
        if not any(p%q==0 for q in primes if q*q<=p):
            primes.append(p)
    return primes


def plus_mod(P,Q,p,a):
    if P is None:
        return Q
    if Q is None:
        return P
    x,z=P
    y,w=Q
    if x==y:
        if (z+w)%p==0:
            return None
        slope=(12*x*x+8*x-8)*pow(2*a*z,-1,p)%p
    else:
        slope=(z-w)*pow(x-y,-1,p)%p
    X=(a*slope*slope*pow(4,-1,p)-1-x-y)%p
    return X,(slope*(x-X)-z)%p


def multiple(n,P,p,a):
    Q=None
    while n:
        if n%2:
            Q=plus_mod(Q,P,p,a)
        P=plus_mod(P,P,p,a)
        n//=2
    return Q


def evaluate(x,t,p):
    h=0
    for u in reversed(x):
        h=(h*t+u.numerator*pow(u.denominator,-1,p))%p
    return h


def reduce_all(L,t,p):
    a=evaluate(alpha,t,p)
    R=[(evaluate(x,t,p),evaluate(z,t,p)) for x,z in L]
    for x,z in R:
        assert (a*z*z-4*x**3-4*x*x+8*x-1)%p==0
    return a,R


def factors(ell):
    # Monic irreducible factors of X^4-4X^2+2 modulo ell.
    if ell==2:
        return [(0,1)]
    roots=[k for k in range(ell) if (k**4-4*k*k+2)%ell==0]
    if roots:
        assert len(roots)==4
        return [((-k)%ell,1) for k in roots]
    if pow(ell,2,16) in (1,15):
        return [(k,0,1) for k in range(ell) if (k*k+4*k+2)%ell==0]
    return [(2,0,-4,0,1)]


def conditions(B):
    tests=[]
    for ell in prime_list(B):
        f=1
        if ell!=2:
            while pow(ell,f,16) not in (1,15):
                f+=1
        if ell**f>B:
            continue
        ff=factors(ell)
        prod=[1]
        for h in ff:
            assert len(h)==f+1
            b=[0]*(len(prod)+f)
            for i,x in enumerate(prod):
                for j,y in enumerate(h):
                    b[i+j]=(b[i+j]+x*y)%ell
            prod=b
        target=[2%ell,0,-4%ell,0,1]
        if ell!=2:
            assert prod==target
        for h in ff:
            v=target[:]
            g=[0]*(5-f)
            for j in reversed(range(5-f)):
                g[j]=v[j+f]
                for k,b in enumerate(h):
                    v[j+k]=(v[j+k]-g[j]*b)%ell
            assert not any(v)
            tests.append((ell,tuple(g)))
    return tests


def witness(c,p,t,n,L):
    ell,g=c
    assert n%ell==0 and n%(ell**2)
    a,R=reduce_all(L,t,p)
    S=None
    for j,b in enumerate(g):
        S=plus_mod(S,multiple(b,R[j],p,a),p,a)
    return multiple(n//ell,S,p,a) is not None


def verify_saturation(L):
    tests=set(conditions(275))
    assert len(tests)==60
    data=[(59,42,57),(131,22,130),(139,81,124),(307,149,282),
          (347,334,339),(419,201,455),(587,390,612),(1187,10,1185),
          (1667,798,1649),(2699,801,2651),(3011,1318,3056),
          (3539,2232,3474),(4507,2130,4572),(7507,7292,7588),
          (9227,4307,9082),(14827,2791,14941),(34403,4243,34181)]
    for p,t,n in data:
        assert p%8==3 and not any(p%d==0 for d in range(2,isqrt(p)+1))
        assert (t**8+2)%p==0
        squares={x*x%p for x in range(p)}
        assert evaluate(alpha,t,p) in squares-{0}
        z=[(4*x**3+4*x*x-8*x+1)%p for x in range(p)]
        assert 1+sum(1 if not v else 2 if v in squares else 0 for v in z)==n
        tests={c for c in tests if n%c[0] or not n%(c[0]**2) or not witness(c,p,t,n,L)}
    assert not tests
    print("All 60 residue tests pass at 17 primes.")


def heights(L):
    # Bound log 2 by the expansion of 2 atanh(1/3).
    s=sum(F(2,(2*k+1)*3**(2*k+1)) for k in range(14))
    assert F(693147180559,10**12)<s<s+F(3,3**29)<F(693147180560,10**12)
    low,high=determinant(gram_interval(L))
    assert 194<low<high<458
    print("Gram determinant between 194 and 458.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    fields()
    L=points()
    heights(L)
    verify_saturation(L)
