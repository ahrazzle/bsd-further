"""Elementary integral, polynomial and index bounds for dyadic-effective.md."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from pathlib import Path
from runpy import run_path
from math import comb, factorial, isqrt, lcm

N = 389
S = 10**24
pi = 3141592653589793238462643     # multiply by S throughout
ln2 = 693147180559945309417232


def up(a,b):
    return -((-a)//b)


def square_root(a,b):
    return isqrt((a*S*S)//b)+1


def decay(t):
    """Upper bound in units of 1/S for exp(-t/S), by Bernoulli."""
    if t>=64*S:
        return 1
    w=(1<<20)*S
    u=up(w*S,w+t)
    for _ in range(20):
        u=up(u*u,S)
    return u


def exp_lower(t):
    v=S-up(t,1<<20)
    assert v>=0
    for _ in range(20):
        v=v*v//S
    return v


@cache
def log_floor(x):
    """Return an approximation in units of 1/S with error < 100."""
    k=0
    while x<1:
        x*=2
        k-=1
    while x>=2:
        x/=2
        k+=1
    assert abs(k)<50
    t=(x-1)/(x+1)
    assert 0<=t<=Q(1,3)
    r=2*sum(t**j/j for j in range(1,55,2))
    return k*ln2+int(S*r)


def constants():
    def atan(q):
        return sum(Q((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(24))
    x=S*(16*atan(5)-4*atan(239))
    assert pi+Q(1,100)<x<pi+Q(99,100)
    assert 20*S<5**49
    t=2*S*sum(Q(1,(3**j)*j) for j in range(1,55,2))
    assert ln2<t<ln2+Q(99,100)
    assert 3**55>100*S
    # 1/(2n)-1/(12n^2) < H_n - log(n) - Euler < 1/(2n).
    n=500
    g=sum(Q(1,j) for j in range(1,n+1))-Q(log_floor(Q(n)),S)-Q(1,2*n)
    assert Q(577215,10**6)+Q(100,S)<g
    assert g+Q(1,12*n*n)+Q(100,S)<Q(577217,10**6)
    assert decay(2*pi)*10**7 < 18675*S
    assert exp_lower(2*(pi+1))*10**7>18674*S
    assert log_floor(Q(N))>596*S//100+100
    assert 1144729*S//10**6 < log_floor(Q(pi,S)) < 1144731*S//10**6
    # -zeta'(2)/zeta(2), by direct sums and an integral tail.
    jmax=200
    den=sum(Q(1,j*j) for j in range(1,jmax+1))+Q(1,jmax+1)
    num=sum(Q(log_floor(Q(j))+100,S*j*j) for j in range(1,jmax+1))
    num+=Q(log_floor(Q(jmax))+100+S,S*jmax)
    assert num<Q(571,1000)*den


def curve_coefficients(m):
    a=[1]*(m+1)
    for p in range(2,m+1):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        if p==2:
            ap=-2
        else:
            chi=[-1]*p
            for j in range(1,(p+1)//2):
                chi[j*j%p]=1
            chi[0]=0
            ap=-sum(chi[(4*t**3+4*t**2-8*t+1)%p] for t in range(p))
            assert ap*ap<=4*p
        L=[1,ap]
        while p**len(L)<=m:
            L.append(ap*L[-1]-(p if p!=389 else 0)*L[-2])
        for n in range(p,m+1,p):
            k,v=0,n
            while v%p==0:
                k+=1
                v//=p
            a[n]*=L[k]
    return a


def input_bounds():
    m=4096
    a=curve_coefficients(m)
    assert a[389]==1
    # t=0.866, frequencies pi*k/(2N).
    t=866*S//1000

    @cache
    def block(k):
        c=pi*k//(2*N)
        w=decay(t*c//S)
        mass=up(S*w,c)
        mean=t+up(S*S,c)
        return up(mass*square_root(mean,S),S)

    def even(k):
        return block(k)+up(41*(block(k+4*N)+block(k+2*N)),10)

    def odd(k):
        return up(block(k),2)+up(21*(block(k+N)+block(k+2*N)),10)

    h=g=b=Q(1,1000)
    for r in [1,N]:
        for n in range(1,m+1):
            if not a[n]:
                continue
            q=Q(a[n]**2,S*r)
            j=4*n*(N//r)
            h+=q*(even(4*j)+up(odd(j),4))
            g+=3*q*even(2*j)
            c=pi*j//N
            base=up(S*decay(t*c//S),c)
            coeff=up(2*(pi+1)*(t+up(S*S,c)),S)+S-6*S**3//(S*S+(c+1)*t)
            b+=q*up(base*coeff,S)
    print("input integrals",*(float(x) for x in (h,g,b)))
    assert h<Q(86,10) and g<Q(292,10) and b<107
    lo=0
    for n in range(1,129):
        c=up(4*(pi+1)*n,N)
        w=max(S,square_root(N,16*n)-1)
        lo+=Q(297*a[n]**2*w*exp_lower(c),100*N*S*c)
    assert lo>19
    area=Q(973,100)
    mu=107*8*Q(22,7)**2/(40*area)
    intercept=Q(80,39)*(2*Q(578,1000)-1+2*Q(571,1000)-
                     Q(16,15)*Q(693,1000)-Q(N-1,2*(N+1))*Q(596,100)+
                     (mu+Q(64,10))/6)
    assert intercept<5
    assert Q(11,2)**2/4+36<Q(661,100)**2
    assert (8*Q(22,7)**2*Q(661,100))**4*(1+Q(1,N))**2*Q(882,1000)**2 < 112**4*N


@cache
def E1(den,k,j):
    # Argument pi*j*j/(2^k * den), den a rational in [1,2).
    a,b=den.numerator,den.denominator
    p=pi*j*j*b*(1<<max(0,-k))
    q=a*(1<<max(0,k))
    if p>=16*S*q:
        return None
    x=p//q
    logs=log_floor(Q(pi,S))+2*log_floor(Q(j))-log_floor(den)-k*ln2
    value=-577216*S//10**6-logs
    term=S
    for l in range(1,91):
        term=term*x//(l*S)
        value+=(1 if l%2 else -1)*(term//l)
    return value


@cache
def kernel(den,k):
    # Approximate B_1 at 16Ny = den * 2^k.
    if k>=6:
        val=pi*(log_floor(den)+k*ln2-123075*S//100000)//(4*S)
    else:
        val=0
        j=1
        while True:
            t=E1(den,k,j)
            if t is None:
                break
            val+=(1 if j%4==1 else -1)*(t//j)
            j+=2
        assert j<=21
    return val


def kernels(q):
    accum=[0]*9
    small=[0]*9
    count=64
    for k in range(14):
        for j in range(count):
            left=Q(count+j,count)
            right=Q(count+j+1,count)
            y=left*(1<<k)/(16*N)
            delta=(right-left)*(1<<k)/(16*N)
            a=pi*4*y.numerator//y.denominator
            h=min(Q(square_root(y.denominator,y.numerator),8*S),
                  Q(decay(a),S-decay(8*a)))
            measure=Q(square_root(y.denominator,y.numerator),S)*h*delta
            lo=[Q(kernel(left,k-2*u),S)-Q(1,5000) for u in range(7)]
            hi=[Q(kernel(right,k-2*u),S)+Q(1,5000) for u in range(7)]
            for z in (q,-q):
                L,R=-hi[0],-lo[0]
                for i in range(1,7):
                    a,b=lo[i]*z**i,hi[i]*z**i
                    L+=min(a,b)
                    R+=max(a,b)
                lo.append(L)
                hi.append(R)
            for i in range(len(accum)):
                v=max(abs(lo[i]),abs(hi[i]))
                (small if k<2 else accum)[i]+=up(v.numerator**2*measure.numerator*S,v.denominator**2*measure.denominator)
    caps=[]
    for i,a in enumerate(accum):
        c=Q(square_root(2*a,3*S)+square_root(small[i],3*S),S)*16*Q(22,7)
        assert a>=2*small[i]
        c+=Q(55,100) if i in (0,7,8) else Q(1,1000)
        caps.append(c)
    print("kernels",q,*(round(float(c),6) for c in caps))
    return caps


@cache
def poly(n):
    # 2^n b_n(2t-1).
    if n==0:
        return [2,-3]
    if n==1:
        return [-2,6]
    a=poly(n-1)
    return [(6*x-3*y-2*z) for x,y,z in zip([0]+a,a+[0],poly(n-2)+[0,0])]


@cache
def bernstein(n):
    return [[comb(j,k)*factorial(k)*factorial(n-k) for k in range(j+1)]
            for j in range(n+1)]


def peak(u,cost=Q(0)):
    # Bound max 2(1-t)|u(t)|^2/(1+2*cost*t), with positive denominator.
    den=1
    for x in u:
        den=lcm(den,x.denominator)
    assert all(den%x.denominator==0 for x in u)
    a=[int(x*den) for x in u]
    n=2*len(a)-1
    c=[0]*(n+1)
    for i,x in enumerate(a):
        for j,y in enumerate(a):
            c[i+j]+=2*x*y
            c[i+j+1]-=2*x*y
    d=den*den*factorial(n)
    p=[up(sum(x*y for x,y in zip(row,c))*S,d) for row in bernstein(n)]
    best=1
    stack=[(p,0,cost.denominator,cost.denominator+2*cost.numerator,cost.denominator)]
    while stack:
        b,r,l,h,q=stack.pop()
        best=max(best,up(b[0]*q,l),up(b[-1]*q,h))
        if max(b)*100*q<=101*best*min(l,h):
            continue
        assert r<25
        left=[b[0]]
        right=[b[-1]]
        while len(b)>1:
            b=[(x+y+1)//2 for x,y in zip(b,b[1:])]
            left.append(b[0])
            right.append(b[-1])
        stack.append((left,r+1,2*l,l+h,2*q))
        stack.append((right[::-1],r+1,l+h,2*h,2*q))
    return Q(101*best,100*S)


def polynomial(n,j,coeff):
    a=[Q(x,2**(n+j)) for x in poly(n+j)]
    for i,t in coeff:
        for h,x in enumerate(poly(n+i)):
            a[h]+=t*Q(x,2**(n+i))
    return a


def off(n,C,z):
    plus=polynomial(n,1,[(0,z)])
    minus=polynomial(n,1,[(0,-z)])
    terms=[(C[7]/(2*z),peak(plus,Q(4)),Q(86,10)+Q(8*292,90)),
           (C[8]/(2*z),peak(minus,Q(-2,5)),Q(86,10)-Q(4*19,45))]
    for s in range(2,7):
        terms.append((C[s],peak(polynomial(n,s,[(s%2,-z**(s-s%2))])),Q(86,10)))
    return sum(c*Q(square_root(3*(p*k).numerator,4*(p*k).denominator),S) for c,p,k in terms)+Q(1,50)


def cusp(p,b,d,u,A):
    L=p//b
    series={}
    for r in range(1,b):
        if r%16 in (u,16-u):
            series[r]=[A[k]*pow(k,-1,p)%p for k in range(r,b*L,b)]
    basis=[{} for _ in range(b)]
    prior=[(1,0,[1]+[0]*(L-1))]
    for level in range(1,d+1):
        nxt=[]
        for start,a,v in prior:
            for r,w in series.items():
                if r<start:
                    continue
                x=[sum(v[i]*w[j-i] for i in range(j+1))%p for j in range(L)]
                q,t=divmod(a+r,b)
                y=([0]*q+x)[:L]
                for i,z in enumerate(y):
                    if z%p:
                        if i not in basis[t]:
                            basis[t][i]=[(j*pow(z,-1,p))%p for j in y]
                            nxt.append((r,a+r,x))
                            break
                        for k in range(i+1,L):
                            y[k]=(y[k]-z*basis[t][i][k])%p
                else:
                    if level<d:
                        return 0
        prior=nxt
    return sum(map(len,basis))

def height_caps():
    a=curve_coefficients(2400)
    out={}
    for z,r in [(Q(9,10),range(9,15)),(Q(24,25),range(15,43))]:
        C=kernels(z)
        for n in r:
            u=off(n,C,z)
            h=(n-1)*Q(1422,1000)+5+Q(400,973)*(u+112*Q(square_root(1,2**(n-1)),S))
            out[n]=up(10*h.numerator,h.denominator)
    print("height tenths",list(out.values()))
    assert max(out.values())<=730
    assert list(out.values())==[
        605,558,529,511,500,493,487,484,484,487,490,495,501,509,517,526,535,
        545,555,565,576,587,598,609,620,632,644,656,668,680,692,705,717,730]
    return out,a


def norm_caps(unit):
    mul,norm,det=(unit[t] for t in ('mul','norm','det'))
    vertices=unit['bound'](0,Q(1477,1000))
    k=2*(Q(1,2)+Q(693,1000)*Q(27,32))
    for sign in (-1,1):
        for x,y,z in ((1,2,1),(3,2,1),(1,-2,-1),(1,-2,-3)):
            p,q=k.numerator,k.denominator
            vertices.add((2*p,sign*x*p,y*p,sign*z*p,q))
    caps=[15,13,10,12]
    for a,b,c,d,h in vertices:
        G=[[a,b,c,d],[b,2*a+c,b+d,c],[c,b+d,2*a,b-d],[d,c,b-d,2*a-c]]
        for i in range(4):
            minor=det([row[:i]+row[i+1:] for row in G[:i]+G[i+1:]])
            assert 73*h*minor<(caps[i]+1)**2*det(G)
    assert 73**2 < Q(1477,1000)**2*2444
    targets={p:730 for p in range(239,2444) if p%32 in (15,17)
             and all(p%d for d in range(2,isqrt(p)+1))}
    for v in product(range(caps[0]+1),*(range(-n,n+1) for n in caps[1:])):
        p=abs(norm(v))
        if p in targets:
            i,j,k,l=mul(v,v)
            m=min(10*(a*i+b*j+c*k+d*l)//h for a,b,c,d,h in vertices)
            targets[p]=min(targets[p],m)
    return targets


def check(heights,A):
    fw=run_path(str(Path(__file__).with_name("dyadic-forward.py")))
    lower=norm_caps(fw["unit"])
    frames={401:(29,5),433:(29,5),593:(30,5),881:(30,8),
            977:(31,6),1009:(31,6),1201:(31,7),1297:(31,8)}
    for p,(n,d) in frames.items():
        assert p in lower
        t=min(cusp(p,32,d,u,A) for u in (1,3))
        print("cusp",p,n,d,t)
        assert 0<t<p and 2**(n-4)*t>3120*((p-1)*d*(p+t)+t*(t-1))
    last={}
    for n,h in heights.items():
        for p,v in lower.items():
            if v>=h:
                continue
            if p%32==15:
                if n<35:
                    last[p]=n
                    continue
                b=fw["spectral"](n,p)
                f=Q(2,p-1)+Q(1,p if (A[p]**2-1)%p==0 else p**2)
                if 2**n*(1-f)>12480*(p-1)*p*p*f*(1+b):
                    continue
            else:
                if n>32 or (p in frames and n>=frames[p][0]):
                    continue
                if 2**(n-4)*142>1560*((p-1)*16*(p+142)+142*141):
                    continue
            last[p]=n
    for r in (15,17):
        print("last",[(p,n) for p,n in sorted(last.items()) if p%32==r])
    assert last=={
        239:34,271:34,367:35,431:35,463:35,719:37,751:37,911:37,1039:38,
        1103:38,1231:38,1327:38,1423:38,1487:39,1583:39,
        241:27,337:28,401:28,433:28,593:29,881:29,977:9,1009:30,1201:30,1297:30}
    return last


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    constants()
    input_bounds()
    check(*height_caps())
