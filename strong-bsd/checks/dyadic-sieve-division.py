"""Separate local index checks with the division polynomials on the original curve."""
from math import isqrt
from pathlib import Path
from runpy import run_path
from cypari2 import Pari

if not __debug__:
    raise RuntimeError("run with assertions enabled")
D = run_path(str(Path(__file__).resolve().with_name("dyadic-rank-thirty-three.py")))
pari = Pari()
pari.allocatemem(128 << 20, 512 << 20, silent=True)
pari("default(nbthreads,1)")
curve = pari.ellinit([0,1,1,-2,0])
CASES = [205441, 108626689, 113729729, 347390081, 534185473, 1811412353]


def column(a):
    return pari.Col([pari(x.numerator)/x.denominator for x in a])


def polynomials():
    """Use v as a single generator. Compute its relation and all the point coordinates."""
    v = (0,)*16+D["one"][:16]
    powers = [D["one"]]
    for _ in range(32):
        powers.append(D["mul"](v,powers[-1]))
    basis = pari.Mat([column(a) for a in powers[:32]])
    index = basis.matdet()
    assert index
    inv = basis**(-1)

    def pol(a):
        return pari.Polrev(inv*column(a))

    f = pari("x^32")-pol(powers[32])
    gamma = pol(D["gamma"])
    pts = [(36*pol(x)+12,108*pol(z)) for x,z in D["points"]()]
    return f,index,gamma,pts


def parameter(X,Z,Y2,n):
    """Return the formal parameter divided by b at [n]P, modulo p^2."""
    A,B = -3024,46224
    assert Y2 == X**3 + A*X + B
    values = {
        0: X*0, 1: X*0+1, 2: X*0+1,
        3: 3*X**4+6*A*X**2+12*B*X-A*A,
        4: 2*(X**6+5*A*X**4+20*B*X**3-5*A*A*X**2
              -4*A*B*X-8*B*B-A**3)
    }
    h2 = 16*Y2**2
    # W_j = psi_j for j odd, psi_j/(2Y) for j even.
    # The block recursion avoids recursing once for every bit of n.
    for bit in range(n.bit_length()-1,-1,-1):
        center = n >> bit
        new = {}
        for j in range(max(0,center-4),center+5):
            if j in values:
                new[j] = values[j]
                continue
            k = j//2
            a,b,c,d,e = (values[i] for i in range(k-2,k+3))
            if j%2:
                u = e*c**3
                t = b*d**3
                new[j] = u-h2*t if k%2 else h2*u-t
            else:
                new[j] = c*(e*b**2-a*d**2)
        values = new
    a,b,c,d,e = (values[i] for i in range(n-2,n+3))
    assert (Y2 if n%2 == 0 else 1)*c**2 == 0
    num = 4*Z*b*c*d
    den = e*b**2-a*d**2
    q = num/den
    assert den*(1/den) == 1 and q*den == num
    return q


def check(p,f,index,gamma,pts):
    assert p>3 and p!=389 and all(p%i for i in range(2,isqrt(p)+1))
    assert index%p and f.poldisc()%p
    a = int(curve.ellap(p))
    assert a*a<=4*p
    field = pari.Mod(f,p)
    u = pari.Mod(pari("x"),field)
    g = pari.Mod(pari.Mod(gamma,p),field)
    q,d,tr = p,1,a
    while u**q != u or g**((q-1)//2) != 1:
        assert d<64
        tr,q,d = tr*tr-2*q,q*q,2*d
    n = q+1-tr
    assert n>4
    ring = pari.Mod(f,p*p)
    gamma = pari.Mod(pari.Mod(gamma,p*p),ring)
    cols = []
    for x,z in pts:
        X,Z = pari.Mod(pari.Mod(x,p*p),ring),pari.Mod(pari.Mod(z,p*p),ring)
        t = parameter(X,Z,gamma*Z**2,n)
        v = t.lift().lift()
        c = [int(v.polcoef(j)) for j in range(32)]
        assert all(x%p==0 for x in c)
        cols.append(pari.Col([x//p for x in c]))
    mat = pari.Mod(pari.Mat(cols),p)
    rank = mat.matrank()
    assert rank==16
    print("prime",p,"trace",a,"extension degree",d,"rank",rank,flush=True)


if __name__ == "__main__":
    data = polynomials()
    for p in CASES:
        check(p,*data)
