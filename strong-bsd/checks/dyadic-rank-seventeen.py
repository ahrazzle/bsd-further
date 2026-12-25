"""Relative lattice calculation for the degree-32 odd-reflection field at 389."""
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, lcm
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
A = runpy.run_path(str(HERE / "dyadic-saturation.py"))
one8,zero8,alpha,beta = (A[k] for k in ("one","zero","alpha","beta"))
v8,t8,cmul,rho0 = (A[k] for k in ("vector","times","product","rho0"))
add,minus,scale = (A[k] for k in ("add","minus","scale"))
one = one8+zero8
unit = v8(1,0,2,0,0,0,0,1)
gamma = zero8+unit
delta = (scale(v8(0,3,-3,0,2,-1,-1,2),F(1,2)),
         scale(v8(2,-3,1,2,-2,0,2,-1),F(1,2)))


def field():
    A["fields"]()
    assert A["norm"](unit) == 1
    assert cmul(cmul(delta,delta),(unit,zero8)) == cmul(beta,rho0(unit))
    a = (one8,zero8)
    for _ in range(8):
        a = cmul(A["rho"](a),delta)
    assert a == (zero8,one8)
    bar = (delta[0],scale(delta[1],-1))
    r,s = A["rho"](bar)
    assert cmul(bar,(r,scale(s,-1))) == (one8,zero8)
    print("Degree-32 rotation, norm and reflection identities verified.")


def mul(a,b):
    # Q(t,w), t^8=-2, w^2=alpha. First eight components are w-free.
    r = add(t8(a[:8],b[:8]),t8(alpha,t8(a[8:],b[8:])))
    s = add(t8(a[:8],b[8:]),t8(a[8:],b[:8]))
    return r+s


def conj(a):
    return a[:8]+scale(a[8:],-1)


def norm(a):
    d = mul(conj(a),a)
    assert d[8:] == zero8
    return A["norm"](d[:8])


def inv(a):
    b = conj(a)
    d = mul(a,b)
    b = mul(b,A["inv"](d[:8])+zero8)
    assert mul(a,b) == one
    return b


def check(P):
    x,z = P
    a = add(scale(x,4),scale(one,4))
    rhs = add(mul(x,minus(mul(x,a),scale(one,8))),one)
    assert mul(gamma,mul(z,z)) == rhs
    return P


def chord(x,z,m,s):
    u = minus(minus(scale(mul(gamma,mul(m,m)),F(1,4)),one),s)
    return check((u,minus(mul(m,minus(x,u)),z)))


def plus(P,Q):
    x,z = P
    y,b = Q
    if x == y:
        assert z == b
        a = add(mul(scale(x,12),x),scale(minus(x,one),8))
        m = mul(a,inv(scale(mul(gamma,z),2)))
    else:
        m = mul(minus(z,b),inv(minus(x,y)))
    return chord(x,z,m,add(x,y))


def rotated(x,k=(one8,zero8)):
    a,b = cmul(k,rho0(x[:8]))
    c,d = cmul(cmul(k,beta),rho0(x[8:]))
    return a+c,b+d


def translate(P):
    a,b = rotated(P[0])
    c,d = rotated(P[1],delta)
    return chord(a,c,mul(d,inv(b)),scale(a,2))


def points():
    u = (62,122,44,-25,-10,22,80,13,24,-3,-6,-32,10,-1,30,-33)
    v = (52,64,-72,30,64,-74,46,-44,44,-56,-48,40,-42,0,-6,14)
    b = (-172192,-91044,184396,-97564,-99496,166872,-1960,-119340,
         -150012,32156,97676,-57420,9524,90548,-21460,-56506)
    a = inv(v)
    R = check((mul(u,a),mul(b,mul(a,a))))
    # t and w have valuations 2 and 1 in B_5.
    def order(x):
        return min(16*((n & -n).bit_length()-1)+2*(j%8)+j//8
                   for j,n in enumerate(x) if n)
    assert order(u)-order(v) == -19
    seq = [plus(R,R),translate(R)]
    for _ in range(2,8):
        x,z = seq[-2]
        seq.append(plus(translate(seq[-1]),(x,scale(z,-1))))
    return [R]+seq[1:]


def coeffs(u,v):
    # Norm polynomial of X*v-u recovered in the binomial basis.
    a = [norm(minus(scale(v,i),u)) for i in range(17)]
    c = [F(0)]*17
    b = [F(1)]
    for j in range(17):
        for i,x in enumerate(b):
            c[i] += a[0]*x
        a = [w-x for x,w in zip(a,a[1:])]
        b = [(x-j*y)/(j+1) for x,y in zip([0]+b,b+[0])]
    assert all(x.denominator == 1 for x in c)
    d = gcd(*map(int,c))
    return [int(x)//d for x in c]


def double(u,v):
    a,b,c = mul(u,u),mul(u,v),mul(v,v)
    x = add(mul(a,a),mul(c,add(minus(scale(a,4),scale(b,2)),scale(c,3))))
    y = add(mul(b,minus(scale(a,4),scale(c,8))),mul(c,add(scale(a,4),c)))
    d = gcd(*x,*y)
    return tuple(z//d for z in x),tuple(z//d for z in y)


def coordinates(P):
    d = lcm(*(x.denominator for a in P for x in a))
    return d,tuple(int(x*d) for x in P[0]),tuple(int(x*d) for x in P[1])


def height(P,k):
    d,u,_ = coordinates(P)
    v = scale(one,d)
    for _ in range(k):
        u,v = double(u,v)
    m = max(map(abs,coeffs(u,v))).bit_length()
    print("Norm coefficient bits",m,flush=True)
    lo = F(693147180559,10**12)
    hi = lo+F(1,10**12)
    return ((m-17)*lo/16-1)/4**k,((m+5)*hi/16+1)/4**k


def gram(H):
    # v[j] pairs R with (rho^j + rho^(-j))R.
    v = [F(0)]*16
    v[0] = 2*H[0]
    for k in range(1,4):
        v[2*k] = H[k]-v[0]
        v[16-2*k] = -v[2*k]
    for k in (1,3,5,7):
        v[k] = (H[4+k//2]-3*H[0]-v[2*k])/2
        v[16-k] = -v[k]
    return [[(v[abs(i-j)]+v[i+j])/(2**((i==0)+(j==0)))
             for j in range(8)] for i in range(8)]


def eliminate(G,inverse=False):
    n = len(G)
    M = [list(row)+([F(i==j) for j in range(n)] if inverse else [])
         for i,row in enumerate(G)]
    det = F(1)
    for j in range(n):
        a = M[j][j]
        assert a > 0
        det *= a
        M[j] = [x/a for x in M[j]]
        for i in range(0 if inverse else j+1,n):
            if i != j:
                M[i] = [x-M[i][j]*y for x,y in zip(M[i],M[j])]
    return det,[r[n:] for r in M]


def heights(seq,k=3):
    R = seq[0]
    H = [height(Q,k) for Q in seq[:4]+[plus(R,Q) for Q in seq[1::2]]]
    mid = [(x+y)/2 for x,y in H]
    det,U = eliminate(gram(mid),True)
    lo = hi = det
    for h in product(*H):
        M = gram(h)
        lo = min(lo,eliminate(M)[0])
        t = sum(U[i][j]*M[j][i] for i in range(8) for j in range(8))
        hi = max(hi,det*(t/8)**8)
    print("Covolume bounded by",isqrt(int(lo)),isqrt(int(hi))+1)
    assert lo > 1533**2 and hi < 1672**2
    assert 16*1672/(2*F(82,100)**4)<32768

def factors(n):
    k = 2
    while k*k <= n:
        if n%k == 0:
            yield k
            while n%k == 0:
                n //= k
        k = 3 if k == 2 else k+2
    if n > 1:
        yield n


def chebyshev():
    S = [[2],[0,1]]
    for k in range(2,9):
        a = [0]+S[-1]
        for j,b in enumerate(S[-2]):
            a[j] -= b
        S.append(a)
    assert S[8] == [2,0,-16,0,20,0,-8,0,1]
    S[0] = [1]
    return S


def candidates():
    # S_j(z+1/z) = z^j + z^(-j) for j >= 1, S_0 here denotes 1.
    S = chebyshev()
    tests = {}
    for l in range(3,32768,2):
        if next(factors(l)) != l:
            continue
        d = next(k for k in (1,2,4,8) if pow(l,k,32) in (1,31))
        if l**d >= 32768:
            continue
        rows = set()
        for z in range(l):
            r = z
            for _ in range(3-(d.bit_length()-1)):
                r = (r*r-2)%l
            if r:
                continue
            # Divide S_8 by S_d-z, then convert to the point basis.
            h = S[d].copy()
            h[0] -= z
            a = S[8].copy()
            b = [0]*8
            for k in range(8-d,-1,-1):
                b[k] = a[k+d]%l
                for j,c in enumerate(h):
                    a[k+j] -= c*b[k]
            assert all(x%l == 0 for x in a)
            g = [0]*8
            for k in range(7,-1,-1):
                g[k] = b[k]%l
                for j,c in enumerate(S[k]):
                    b[j] -= c*g[k]
            assert all(x%l == 0 for x in b)
            rows.add(tuple(g))
        assert len(rows)*d == 8
        tests[l] = rows
    assert (len(tests),sum(map(len,tests.values()))) == (445,3531)
    return tests


def place(p):
    # A degree-one place. Each sign is determined by the next square test.
    assert p%8 == 3 and p != 389 and next(factors(p)) == p
    t = pow(-2,pow(8,-1,(p-1)//2),p)
    w = pow(A["evaluate"](alpha,t,p),(p+1)//4,p)
    if (w*w-A["evaluate"](alpha,t,p))%p:
        t = p-t
    assert (t**8+2)%p == (w*w-A["evaluate"](alpha,t,p))%p == 0
    a = A["evaluate"](unit,t,p)*w%p
    if pow(a,(p-1)//2,p) != 1:
        w,a = p-w,p-a
    assert 0 < w < p and pow(a,(p-1)//2,p) == 1
    return t,w,a


def points_mod(p,data):
    t,w,a = place(p)

    def val(x):
        return (A["evaluate"](x[:8],t,p)+w*A["evaluate"](x[8:],t,p))%p

    points = []
    for d,u,v in data:
        invd = pow(d,-1,p)
        x,z = val(u)*invd%p,val(v)*invd%p
        assert (a*z*z-(4*x**3+4*x*x-8*x+1))%p == 0
        points.append((x,z))
    return a,points


def check_order(p,n,a,points):
    # The curve a z^2 = 4x^3+4x^2-8x+1 is isomorphic to E over F_p.
    assert (p+1-n)**2 <= 4*p
    if p < 400:
        s = {x*x%p for x in range(p)}
        w = [(4*x**3+4*x*x-8*x+1)%p for x in range(p)]
        assert n == 1+sum((1 if not y else 2 if y in s else 0) for y in w)
        return
    order = 1
    for P in points:
        assert A["multiple"](n,P,p,a) is None
        m = n
        for l in factors(n):
            while m%l == 0 and A["multiple"](m//l,P,p,a) is None:
                m //= l
        order = lcm(m,order)
        if order*order > 16*p:
            return
    raise ValueError("Insufficient order certificate",p,n)


def witnesses(l,tests,p,n,a,points):
    assert n%l == 0 and n%(l*l) != 0
    pts = [A["multiple"](n//l,P,p,a) for P in points]
    for g in sorted(tests):
        Q = None
        for k,P in zip(g,pts):
            Q = A["plus_mod"](Q,A["multiple"](k,P,p,a),p,a)
        if Q is not None:
            yield g


def saturate(seq):
    data = list(map(coordinates,seq))
    tests = candidates()
    rows = (HERE / "dyadic-rank-seventeen.txt").read_text().splitlines()
    prev = 0
    for row in rows:
        p,n = map(int,row.split())
        assert prev < p
        prev = p
        a,points = points_mod(p,data)
        check_order(p,n,a,points)
        used = 0
        for l in factors(n):
            if l not in tests or n%(l*l) == 0:
                continue
            ok = set(witnesses(l,tests[l],p,n,a,points))
            tests[l] -= ok
            used += len(ok)
        assert used
    assert not any(tests.values())
    print("All 3531 residue tests at 445 possible index primes verified using",len(rows),"places.")


def log_bounds():
    def lower(x):
        y = (x-1)/(x+1)
        return sum(2*y**(2*j+1)/(2*j+1) for j in range(14))

    a = lower(F(2))
    assert F(693147180559,10**12) < a < a+F(3,3**29) < F(693147180560,10**12)
    # For the negative logarithm use a geometric tail bound.
    r = F(11,89)
    b = lower(F(50,39))+2*r**29/(1-r*r)
    assert 30*a/32+lower(F(11,5))/4-b/12 > F(82,100)


def derivative():
    octic = runpy.run_path(str(HERE / "dyadic-octic.py"))
    sums = octic["block_sums"](32,2**20,2**24)
    e = F(271,100)
    middle = sum(F(4*314*v,k*32*1970)/e**k for k,v in sums.items())
    assert (min(sums),max(sums),sum(sums.values())) == (5,20,3214147)
    assert middle < F(7,2)
    assert 314**2*2**24 > 20**2*32**2*389*10000
    assert 1+25*F(694,1000) < 19
    assert 2*F(20,19)**3/e**8 < F(1,100)
    tail = 8*4096*19**3/e**20*F(100,99)
    assert tail < F(1,2)
    assert (16*(62/F(973,100))**4/1533)**2 < 2*13**2
    print("Derivative tails below 7/2 and 1/2. With the partial mean below 27, J_6 < 13.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    field()
    log_bounds()
    seq = points()
    heights(seq)
    saturate(seq)
    derivative()
