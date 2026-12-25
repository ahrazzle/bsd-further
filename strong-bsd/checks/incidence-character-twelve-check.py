"""Self-contained exact checks for incidence-character-twelve.md."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt


class L:
    """Coordinates in 1, i, sqrt(3), i sqrt(3)."""
    def __init__(self, a, b=0, c=0, d=0):
        self.v = a.v if isinstance(a, L) else tuple(map(Q, (a,b,c,d)))

    def __repr__(self):
        return str(self.v)

    def __eq__(self, other):
        return self.v == L(other).v

    def __add__(self, other):
        return L(*(x+y for x,y in zip(self.v,L(other).v)))

    __radd__ = __add__

    def __mul__(self, other):
        vals = [0]*4
        for i,x in enumerate(self.v):
            for j,y in enumerate(L(other).v):
                vals[i^j] += x*y * (-1 if i&j&1 else 1) * (3 if i&j&2 else 1)
        return L(*vals)

    __rmul__ = __mul__

    def __neg__(self):
        return self*(-1)

    def __sub__(self, other):
        return self+(-L(other))

    def __rsub__(self, other):
        return other+(-self)

    def __truediv__(self, other):
        a = L(other)
        v = a.conj(1)*a.conj(2)*a.conj(3)
        b = v*a
        assert b == b.v[0] and b != 0
        return self*v*(1/b.v[0])

    def conj(self, j):
        return L(*(v*(-1)**((i&j).bit_count()) for i,v in enumerate(self.v)))


def add(P, Q, d=1):
    if not P: return Q
    if not Q: return P
    x,y = P
    u,v = Q
    if x == u:
        if y == -v: return None
        slope = (3*x*x+2*d*x-4*d*d)/(2*y)
    else:
        slope = (v-y)/(u-x)
    r = slope*slope-d-x-u
    return r, slope*(x-r)-y


roots = (L(1), L(0,1), L(0,0,1), L(0,0,0,1))
P = L(1,-1,1,-1), L(1,-3,1,-3)
px,py = P
assert py*py == px*px*px+px*px-4*px-8
for j,d in enumerate((1,-1,3,-3)):
    total = None
    for s in range(4):
        sig = (-1)**((j&s).bit_count())
        total = add(total,(px.conj(s),sig*py.conj(s)))
    x,y = total
    assert (x*d, y*d*roots[j]) == [(3,4), (2,-2), (25,-128), (-5,14)][j]

def rhs(d, x):
    return x**3 + d*x**2-4*d*d*x-8*d**3


def count(p):
    return 1 + sum(1 for x,y in product(range(p), repeat=2) if (rhs(1,x)-y*y)%p == 0)


def duplicate(d, x, z):
    f = x**4 + 8*d*d*x*x*z*z+64*d**3*x*z**3+48*d**4*z**4
    g = 4*(x**3*z+d*x*x*z*z-4*d*d*x*z**3-8*d**3*z**4)
    r = gcd(f,g)
    assert r in (1,16)
    return f//r, g//r


def points(d, x, y):
    assert y*y == rhs(d,x)
    # Archimedean and nonarchimedean constants imply this height bound.
    assert 25**3 * 5689 * 1024**9 < 22**27
    small = set()
    for a in range(-21,22):
        for b in range(1,5):
            if gcd(a,b) != 1:
                continue
            v = a**3+d*a*a*b*b-4*d*d*a*b**4-8*d**3*b**6
            if v >= 0 and isqrt(v)**2 == v:
                small.add(Q(a,b*b))
    R = None
    multiples = set()
    for _ in range(6):
        R = add(R,(Q(x),Q(y)),d)
        multiples.add(R[0])
    assert small <= multiples
    # Full logarithmic x-height via the fifth doubled abscissa.
    a,b = x,1
    for _ in range(5):
        a,b = duplicate(d,a,b)
    k = max(abs(a),abs(b)).bit_length()-1
    return sorted(small), (k-Q(10,3))*Q(69,100)/4**5


assert [count(13),count(37)] == [21,41]
assert rhs(1,5)%61 == 0
assert all(pow(x-5*d,30,61) == 60 for d,x in ((1,3),(-1,2),(3,25),(-3,-5)))
assert all(rhs(1,x)%3 for x in range(3))
assert all(rhs(1,x)%53 for x in range(53) if (3*x*x+2*x-4)%53 == 0 and x!=30)
assert rhs(1,30)%53**2 == 2491
assert rhs(1,Q(228,100)) < 0 < rhs(1,Q(229,100))
for d in (1,-1,3,-3):
    assert rhs(d,0)%4 == 0
    for x in range(8):
        if x%4 == 0: assert rhs(d,x)%16 == 8
        if x%4 == 2: assert rhs(d,x)%8 == 4
assert Q(69,100) < 2*(Q(1,3)+Q(1,81))

# Upper bound on the square-root denominator in the negative real period.
breaks = [0,1,Q(3,2),2,Q(9,4),Q(5,2),3]
caps = [5,4,2,2,3,6]
period = Q(2,3)
for l,r,c in zip(breaks,breaks[1:],caps):
    assert all(z**4-Q(784,100)*z*z+Q(164,10) < c*c for z in (l,r))
    period += Q(2)*(r-l)/c
assert period == Q(12,5)

def atan(unit,terms):
    return sum((-1)**j*unit**(2*j+1)/(2*j+1) for j in range(terms))


def disc(a,b,c):
    return a*a*b*b - 4*b**3 - 4*a**3*c - 27*c*c +18*a*b*c


assert disc(1,-4,-8) == -848 and disc(1,4,2) == -212
# Compute minimal polynomial of eta=(theta^2-theta-4)/2 by reduction.
p = [Q(-2), Q(-1,2), Q(1,2)]


def times(a,b):
    out = [Q(0)]*5
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            out[i+j] += u*v
    for j in (4,3):
        out[j-3] += 8*out[j]
        out[j-2] += 4*out[j]
        out[j-1] -= out[j]
    return out[:3]


assert [u+v+4*w for u,v,w in zip(times(p,times(p,p)),times(p,p),p)] == [-2,0,0]
# Rational enclosures via Machin's identity.
pi_lower = 16*atan(Q(1,5),8)-4*atan(Q(1,239),5)
pi_upper = 16*atan(Q(1,5),9)-4*atan(Q(1,239),4)
assert Q(314159265,10**8) < pi_lower < pi_upper < Q(314159266,10**8)
assert pi_lower**2 > 5*Q(7,5)**2
# The fixed dyadic and ternary polynomials in Tate's algorithm.
for d,c in [(1,1),(-1,3),(3,1),(-3,1)]:
    if d % 4 == 1:
        assert all((t**3+t+1)%2 for t in (0,1))
    else:
        assert (-4*d*d+4*d+8)%8 == 0
        a6 = 4*(1+d)*(1-2*d*d)
        assert a6%16 == 0
        roots = sum((t*t+t-a6//16)%2 == 0 for t in (0,1))
        assert c == 1+roots
    if d%3 == 0:
        assert all(rhs(d//3,t)%3 for t in range(3))

# The dyadic minimal model over L.
i = L(0,1)
pi = 1+i
assert pi*pi == 2*i
for x,y in product(range(-2,3),repeat=2):
    oldx = pi*pi*x
    oldy = pi*pi*pi*y+oldx
    assert oldy*oldy-oldx*oldx*oldx-oldx*oldx+4*oldx+8 == (
        -8*i*(y*y+(1-i)*x*y-x**3-x+i))
    X,Y = 1+x, 1+x+y
    assert Y*Y+(1-i)*X*Y-X**3-X+i == (
        y*y+(3-i)*x*y+(3-i)*y-x**3-(1+i)*x*x-2*i*x)
def coeffs(d, nmax):
    vals = [0, 1]
    for n in range(2,nmax+1):
        p = next((k for k in range(2,isqrt(n)+1) if n%k == 0),n)
        if p == n:
            ap = -sum((pow(x**3+d*x*x-4*d*d*x-8*d**3,(p-1)//2,p)+1)%p-1
                      for x in range(p)) if p > 2 else 0
            if p == 2 or d % p == 0:
                assert ap == 0
            vals.append(ap)
        else:
            an = vals[p]*vals[n//p]
            if n%(p*p) == 0 and p not in (2,53) and d%p:
                an -= p*vals[n//(p*p)]
            vals.append(an)
    return vals

# All transcendental evaluations below are enclosed with rational numbers.
B = 10**18
S = 16


def floor_scaled(y):
    return y.numerator*B//y.denominator


def ceil_scaled(y):
    return -floor_scaled(-y)


def mul(x,y):
    return (x[0]*y[0]//B,(x[1]*y[1]+B-1)//B)


def e_minus(x,k):
    assert 0 < x < 1
    value = term = Q(1)
    for j in range(1,k+1):
        term *= -x/j
        value += term
    return value


def scale_interval(a,b,c):
    return min(a*c,b*c), max(a*c,b*c)


def analytic(d,N):
    nmax = 400
    a = coeffs(d,nmax)
    t = isqrt(N*10**16)
    h1 = 2*Q(314159265,t+1)
    h2 = 2*Q(314159266,t)
    assert Q(7,100) < h1 < h2 < 1
    q = (floor_scaled(e_minus(h2/S,9)),ceil_scaled(e_minus(h1/S,10)))
    # q encloses exp(-2 pi/(S sqrt(N))) in units 1/B.
    lower_u = upper_u = lower_l = upper_l = Q(0)
    base = B,B
    for n in range(1,nmax+1):
        base = mul(base,q)
        if a[n] == 0: continue
        step = B,B
        for _ in range(S):
            step = mul(step,base)
        # Fricke fixed-point derivative.
        vals = [Q(v,B)*(1-h*n)*a[n] for v in step for h in (h1,h2)]
        lower_u += min(vals)
        upper_u += max(vals)
        if n > 256: continue
        left = right = 0
        for j in range(S,(256*S)//n):
            left += (step[1]+j-1)//j
            step = mul(step,base)
            right += step[0]//(j+1)
        lo,hi = scale_interval(Q(right,B),Q(left,B),Q(2*a[n],n))
        lower_l += lo
        upper_l += hi

    # A geometric bound for the fixed-point tail. For the integral tail
    # the final mesh position has n*t >= 128 for n <= 256.
    z = Q(94,100)
    assert Q(100,107) < z
    assert z*Q(402,401)**2 < Q(95,100)
    err_u = 4*401**2*z**401*20
    err_l = (4*256*z**128/(128*Q(7,100))
             +4*z**257/(257*Q(7,100)*(1-z)))
    return (lower_u-err_u,upper_u+err_u), (lower_l-err_l,upper_l+err_l)


def show(pair):
    return (pair[0]//Q(1,1000), -((-pair[1])//Q(1,1000)))


for d,N,x,y,c in ((1,848,3,4,1),(-1,212,2,-2,3),(3,1908,25,-128,1),(-3,7632,-5,14,1)):
    small,reg = points(d,x,y)
    period_lower = Q(7,5) if d > 0 else Q(12,5)
    if abs(d)==3:period_lower /= Q(7,4)
    fixed,lead = analytic(d,N)
    print(d,small,reg,show(fixed),show(lead),int(2000*reg*c*period_lower))
    assert fixed[0]>0 and 0<lead[0] and lead[1]<2*reg*c*period_lower
