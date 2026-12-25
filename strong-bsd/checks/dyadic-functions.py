"""Explicit modular functions at level 389. See dyadic-functions.md."""
from math import isqrt
from pathlib import Path
from runpy import run_path

N=389
terms=381
coefficients=run_path(str(Path(__file__).with_name("dyadic-uniform.py")))["coefficients"]


def representatives():
    inv=[0]+[pow(j,-1,N) for j in range(1,N)]

    def rep(t):
        t%=N
        return min(t,N-t,inv[t],N-inv[t])

    return inv,rep,[j for j in range(1,N) if rep(j)==j]


def four():
    inv,rep,ids=representatives()
    assert len(ids)==98

    def sq(j):
        x=j%N
        return x*(N-x)

    def dc(j):
        return (N if j%N==0 else 0)-N*N+6*sq(j)

    rows={a:[0]*terms for a in ids}
    for a,r in rows.items():
        z=sum(dc(j)*dc(a*j) for j in range(N))
        assert z%N==0
        r[0]=z//N
        for d in range(1,terms):
            z=d*(144*(sq(a*d)+sq(inv[a]*d))-48*N)
            for j in range(d,terms,d):
                r[j]+=z
    sig=[0]*terms
    e4=[1]+[0]*(terms-1)
    for d in range(1,terms):
        for j in range(d,terms,d):
            sig[j]+=d
            e4[j]+=240*d**3
        for e in range(1,min(d+1,terms-d)):
            a=rep(d*inv[e])
            z=144*N*d*e
            if d!=e:
                z*=2
            if a*a%N in (1,N-1):
                z*=2
            row=rows[a]
            for j in range(d,terms-e,d):
                for k in range(j+e,terms,e):
                    row[k]+=z
    for j in range(1,terms):
        z=576*N*sum(sig[i]*sig[j-i] for i in range(1,j))
        for r in rows.values():
            r[j]+=z
    for j in range(terms):
        assert (6-5*N)*e4[j]+5*rows[1][j]==(N**4 if j==0 else 0)
    return [e4]+list(rows.values())


def coordinates(p):
    assert p>terms+1
    h=coefficients(terms)[1:]
    assert h[0]==1
    u,v,w=[1],[-2],[1]
    for n in range(1,terms):
        a=sum(h[j]*v[n-j] for j in range(1,n+1))
        m=sum(u[j]*u[n-j] for j in range(1,n))
        b=4*(m+sum(u[j]*w[n-j] for j in range(1,n)))
        if n>=2:
            b+=4*w[n-2]
        if n>=4:
            b-=8*u[n-4]
        if n==6:
            b+=1
        b-=sum(v[j]*v[n-j] for j in range(1,n))
        u.append((4*a-b)*pow(4*(n+1),-1,p)%p)
        v.append(((n-2)*u[n]-a)%p)
        w.append((2*u[n]+m)%p)
    return u,v

class Packed:
    """Store small residue coefficients in separate base-2^bits slots."""
    def __init__(self,p):
        self.p=p
        self.bits=(terms*p*p).bit_length()
        self.mask=(1<<self.bits)-1
        self.limit=(1<<(self.bits*terms))-1
        self.pivots={}

    def pack(self,r):
        return sum((a%self.p)<<(self.bits*i) for i,a in enumerate(r))

    def reduced(self,x,m):
        for i in range(m):
            yield (x&self.mask)%self.p
            x >>= self.bits

    def multiply(self,x,y):
        return self.pack(self.reduced((x*y)&self.limit,terms))

    def insert(self,x,idnum=None):
        size=0 if idnum is None else 458
        v=0 if idnum is None else 1<<(self.bits*idnum)
        for j in range(terms):
            a=(x&self.mask)%self.p
            if a:
                if j not in self.pivots:
                    self.pivots[j]=(pow(a,-1,self.p),
                                    self.pack(self.reduced(x,terms-j)),
                                    self.pack(self.reduced(v,size)))
                    return None
                inv,row,op=self.pivots[j]
                f=(-a*inv)%self.p
                x+=f*row
                v+=f*op
            x>>=self.bits
        return list(self.reduced(v,size))


class Evaluator:
    """Use an elliptic source y^2=x^3+a*x+b with a cyclic 389-line."""
    def __init__(self,p):
        assert p>terms+1 and p!=N
        assert all(p%d for d in range(2,isqrt(p)+1))
        m=Packed(p)
        self.p=p
        fourrows=[m.pack(r) for r in four()]
        for r in fourrows:
            assert m.insert(r) is None
        print("M4",len(m.pivots),max(m.pivots))
        m.pivots={}
        self.indices=[(i,j) for i in range(3)
                      for j in range(i,99 if i<2 else 34)]
        eight=[m.multiply(fourrows[i],fourrows[j]) for i,j in self.indices]
        assert len(eight)==229
        for r in eight:
            assert m.insert(r) is None
        print("M8",len(m.pivots),max(m.pivots))
        self.relations=[]
        u,v=coordinates(p)
        for j,r in ((2,u),(3,v)):
            m.pivots={}
            h=[]
            for i,e in enumerate(eight):
                assert m.insert((e<<(m.bits*j))&m.limit,i) is None
            s=m.pack(r)
            for i,e in enumerate(eight):
                row=m.insert(m.multiply(e,s),229+i)
                if row is not None:
                    h.append(row)
            print("map",j,len(m.pivots),max(m.pivots))
            assert len(m.pivots)==229+40*j and len(h)==229-40*j
            self.relations.append(h)

    def evaluate(self,a,xs):
        """xs[t] is the abscissa of t times a generator for 1<=t<N."""
        p=self.p
        ids=representatives()[2]
        v=[(-48*a)%p]
        for u in ids:
            v.append((144*sum(xs[t]*xs[t*u%N] for t in range(1,N)))%p)
        vals=[(v[i]*v[j])%p for i,j in self.indices]
        out=[]
        for rel in self.relations:
            def pair(row):
                return sum(a*b for a,b in zip(row,vals,strict=True))%p

            y=None
            pole=False
            for row in rel:
                z=pair(row[:229])
                h=pair(row[229:])
                if not h:
                    pole|=bool(z)
                else:
                    assert not pole
                    w=(-z*pow(h,-1,p))%p
                    assert y is None or y==w
                    y=w
            assert pole==(y is None)
            out.append(y)
        x,w=out
        if x is None:
            assert w is None
            return None
        assert (w*w-4*x**3-4*x*x+8*x-1)%p==0
        return x,((w-1)*pow(2,-1,p))%p


def source_kernel(p):
    # y^2=x^3-x. Start with sixteen times (6,4441).
    def add(P,Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x,y=P
        u,v=Q
        if x==u and (y+v)%p==0:
            return None
        if x==u:
            h=(3*x*x-1)*pow(2*y,-1,p)%p
        else:
            h=(v-y)*pow(u-x,-1,p)%p
        z=(h*h-x-u)%p
        return z,(h*(x-z)-y)%p

    P=(6,4441)
    assert (P[1]**2-P[0]**3+P[0])%p==0
    for _ in range(4):
        P=add(P,P)
    xs=[None]
    R=P
    for _ in range(1,N):
        xs.append(R[0])
        R=add(R,P)
    assert R is None
    return xs


def quotient(p,a,b,xs,r):
    assert (r**3+a*r+b)%p==0
    h=(3*r*r+a)%p
    u=(-3*r*r-4*h)%p
    v=(2*r**3-8*r*h)%p
    ys=[None]+[(x+h*pow(x-r,-1,p))%p for x in xs[1:]]
    return u,v,ys,(-2*r)%p


def test():
    p=6089
    ev=Evaluator(p)
    xs=source_kernel(p)
    assert ev.evaluate(-1,xs) is None
    for r in (0,1,p-1):
        a,b,ys,s=quotient(p,-1,0,xs,r)
        assert ev.evaluate(a,ys) is None
        points=[]
        for t in range(p):
            if t!=s and (t**3+a*t+b)%p==0:
                u,v,z,d=quotient(p,a,b,ys,t)
                points.append(ev.evaluate(u,z))
        if r==0:
            assert points==[None,None]
        else:
            assert len(points)==2
            x,y=points[0]
            assert (8*x-1)%p==0 and (128*(2*y+1)**2-9)%p==0
            assert points[1]==(x,(-y-1)%p)
        print("direction, images",r,points)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    test()
