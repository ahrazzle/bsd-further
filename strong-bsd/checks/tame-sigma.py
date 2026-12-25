"""Exact arithmetic for the ordinary 11-adic height, independent of PARI."""
from fractions import Fraction as Q
from math import comb

p = 11
A,B = -73,72
P,R = (Q(-8),Q(12)),(Q(-1),Q(12))
disc = 4*A**3+27*B**2
assert disc != 0 and disc % p
adj = ((4*A*A,-6*A*B,9*B*B),(-9*B,-2*A*A,3*A*B),(6*A,-9*B,-2*A*A))


def convolve(f,g):
    ans = [0]*(len(f)+len(g)-1)
    for j,c in enumerate(g):
        if c:
            for i,x in enumerate(f):
                ans[i+j] += x*c
    return ans


def reduce_differential(poly,r):
    """Class of poly(x) dx/(2 y^(2r+1)) in the basis omega,x omega."""
    scale = 1
    while r:
        # Divide by f=x^3+Ax+B and solve E f' = remainder (mod f).
        u = [0]*max(2,len(poly)-3)
        for i in reversed(range(3,len(poly))):
            c = u[i-3] = poly[i]
            poly[i-2] -= A*c
            poly[i-3] -= B*c
        e0,e1,e2 = [sum(z*x for z,x in zip(row,poly)) for row in adj]
        assert A*e0-3*B*e1 == disc*poly[0]
        assert -2*A*e1-3*B*e2 == disc*poly[1]
        assert 3*e0-2*A*e2 == disc*(poly[2] if len(poly)>2 else 0)
        k = 2*r-1
        poly = [x*(disc*k) for x in u]
        poly[0] += (2-3*k)*e1
        poly[1] += (4-3*k)*e2
        scale *= disc*k
        r -= 1
    # Subtract multiples of d(x^i y).
    while len(poly)>2:
        i = len(poly)-3
        c = poly.pop()
        poly = [x*(2*i+3) for x in poly]
        poly[i] -= c*(2*i+1)*A
        if i:
            poly[i-1] -= c*2*i*B
        scale *= 2*i+3
    return [Q(c,scale) for c in poly]


def residue(x,m):
    x = Q(x)
    return x.numerator*pow(x.denominator,-1,m) % m


def frobenius(n):
    """Columns of the p-power pullback on the affine Weierstrass model."""
    f = [B,A,0,1]
    q = [1]
    for _ in range(p):
        q = convolve(q,f)
    delta = [(f[j//p] if j%p == 0 else 0)-c for j,c in enumerate(q)]
    while delta[-1] == 0:
        delta.pop()
    assert len(delta)-1 == 3*p-2 and all(v%p == 0 for v in delta)
    m = p**n
    F = [[0,0],[0,0]]
    power = [1]
    for j in range(n+2):
        coeff = Q(p*(-1)**j*comb(2*j,j),4**j)
        r = (p*(2*j+1)-1)//2
        for i in (0,1):
            poly = [0]*((i+1)*p-1)+power
            v = reduce_differential(poly,r)
            for k in (0,1):
                z = residue(coeff*v[k],m)
                F[k][i] = (F[k][i]+z) % m
        power = convolve(power,delta)
    (a,b),(c,d) = F
    assert (a+d+4)%m == (a*d-b*c-p)%m == 0 and a%p == c%p == 0
    # The ordinary eigenvector is eta + s omega. The matrix columns
    # above are the pullbacks of omega and eta, respectively.
    s = 0
    for _ in range(n):
        s = (a*s+b)*pow(c*s+d,-1,m) % m
    u = (c*s+d)%m
    assert u%p and (u*u+4*u+p)%m == 0 and (a*s+b-u*s)%m == 0
    return F,u,s


def add(U,V):
    x,y = U
    z,w = V
    assert y*y == x*x*x+A*x+B and w*w == z*z*z+A*z+B
    slope = (3*x*x+A)/(2*y) if U == V else (y-w)/(x-z)
    u = slope**2-x-z
    return u,slope*(x-u)-y


def plog(a,n):
    """The p-adic logarithm of a p-adic unit modulo p^n."""
    assert a%p
    m = p**n
    x = pow(a,p-1,m*p**2)-1
    s = Q(0)
    for j in range(1,2*n+1):
        s += Q((-1)**(j-1)*x**j,j)
    return residue(s/(p-1),m)


def h(U,n,s):
    """Height using t^2=1/x and a formal multiple reducing well elsewhere."""
    for _ in range(4):
        U = add(U,U)
    x,y = U
    num,den = x.numerator,x.denominator
    assert den%p**2 == 0 and num%p != 0
    for q in (2,5,7,17):
        if den%q:
            assert (2*residue(y,q))%q or (3*residue(x,q)**2+A)%q
    # C(z)=(1+A z^2+B z^3)^(-1/2) gives omega=C(t^2) dt.
    C = [Q(1)]
    for i in range(1,n):
        C.append(-sum((2*i-j)*c*C[i-j] for j,c in [(2,A),(3,B)] if i>=j)/Q(2*i))
    zeta = [-(c+(s*C[i-1] if i else 0))/(2*i-1) for i,c in enumerate(C)]
    series = convolve(zeta,C)
    assert series[0] == 1
    correction = sum(series[i]/(i*x**i) for i in range(1,n))
    return (plog(num,n)-residue(correction,p**n))*pow(16**2,-1,p**n) % p**n


def matrix(digits):
    n = digits+2
    m = p**n
    F,u,s = frobenius(n)
    a,b = h(P,n,s),h(R,n,s)
    c = (h(add(P,R),n,s)-a-b)*pow(2,-1,m) % m
    d = (a+b-h(add(P,(R[0],-R[1])),n,s))*pow(2,-1,m) % m
    assert c == d and (a%p,b%p,c%p) == (0,0,0)
    log = plog(2,n)
    assert log%p == 0 and log%p**2
    k = pow(log//p,-1,p**digits)
    x,y,z = [(v//p)*k % p**digits for v in (a,b,c)]
    det = (x*y-z*z) % p**digits
    e = (1-pow(u,-1,p**digits))**2 % p**digits
    return F,u,s,((x,z),(z,y)),det,e


def check_pari(digits,answer):
    """Optional independent comparison, including ten integral translations."""
    from cypari2 import Pari
    pari = Pari()
    m = p**digits
    n = digits+2
    F,u,s,G,det,e = answer
    pari(f"default(nbthreads,1);B=ellinit([-73,72]);U=[-8,12];V=[-1,12];n={n+6}")
    print("PARI",pari("version()"))
    F0 = pari("lift(ellpadicfrobenius(B,11,n))")
    assert [[int(F0[i,j]) % p**n for j in (0,1)] for i in (0,1)] == F
    assert int(pari("lift(ellpadics2(B,11,n))")) % p**n == s
    pari("v=log(2+O(11^n)); H=ellpadicheightmatrix(B,11,n,[U,V])*[1,-ellpadics2(B,11,n)]~")
    M = pari("lift(H/v)")
    assert tuple(tuple(int(M[i,j]) % m for j in (0,1)) for i in (0,1)) == G
    pari("W=ellpadicheightmatrix(B,11,n,[U,V]);F=W*[1,0]~;T=W*[0,1]~")
    # For eta_r=(X+r)omega, the vector coordinates transform as f_r=f_0-rg.
    # Report a discrepancy if the installed library uses the opposite sign.
    for r in (-9,-3,-1,0,1,2,3,9,11,33):
        pari(f"r={r};C=ellinit([0,-3*r,0,3*r^2-73,72+73*r-r^3]);P=[-8+r,12];Q=[-1+r,12]")
        pari("J=ellpadicheightmatrix(C,11,n,[P,Q]);f=J*[1,0]~;g=J*[0,1]~")
        assert int(pari("valuation(ellpadics2(C,11,n)+r-ellpadics2(B,11,n),11)")) >= n-1
        assert int(pari("valuation(g-T,11)")) >= n
        pos = int(pari("valuation(f-F-r*T,11)")) >= n
        neg = int(pari("valuation(f-F+r*T,11)")) >= n
        raw = int(pari("lift(ellpadicregulator(C,11,n,[P,Q])/v^2)")) % m
        adjusted = int(pari("lift(matdet(f-2*r*g-ellpadics2(C,11,n)*g)/v^2)")) % m
        if r == 0:
            assert raw == det
        assert (neg and raw == det) or (pos and adjusted == det)
        print("shift",r,"raw determinant mod 121",raw%(p*p),
              "invariant" if raw == det else "opposite sign for r*g")


def main():
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pari",action="store_true")
    parser.add_argument("--digits",type=int,default=15)
    args = parser.parse_args()
    assert 2 <= args.digits <= 50
    n = args.digits
    result = matrix(n)
    F,u,s,G,det,e = result
    m = p**min(n,15)
    assert s%m == 272626343409054346 % m
    assert det%m == 3947004961769190 % m
    assert e%m == 3915341117407384 % m
    print("digits",n,"Frobenius",F,"unit root",u,"slope",s)
    print("Gram",G,"determinant",det,"ordinary factor",e)
    if args.pari:
        check_pari(n,result)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    main()
