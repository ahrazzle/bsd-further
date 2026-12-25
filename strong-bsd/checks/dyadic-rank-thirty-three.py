"""Checks in the degree-64 field in the CM tower at 389."""
from fractions import Fraction as F
from pathlib import Path
from math import gcd, isqrt, lcm
import runpy

HERE = Path(__file__).resolve().parent
B = runpy.run_path(str(HERE / "dyadic-rank-seventeen.py"))
add, minus, scale = (B[k] for k in ("add", "minus", "scale"))
one16, mul16, rot16 = (B[k] for k in ("one", "mul", "rotated"))
zero16 = (0,)*16
gamma6, delta6 = B["gamma"], B["delta"]
one = one16+zero16
u7 = (1,0,-1,1,0,1,-1,2,0,-2,2,-2,2,-2,2,-1)
gamma = zero16+u7
delta = (scale((16,-15,12,-8,3,1,-5,7,27,-20,10,-1,-7,13,-16,16), F(1,2)),
         scale((8,1,-8,12,-15,14,-11,8,-11,22,-28,29,-26,19,-11,2), F(1,2)))


def complex_mul(x,y,mul):
    a,b=x
    c,d=y
    return minus(mul(a,c),mul(b,d)),add(mul(a,d),mul(b,c))


def invol(x):
    return x[0],scale(x[1],-1)


def rho5(x):
    a,b=rot16(x[0])
    c,d=rot16(x[1])
    return minus(a,d),add(b,c)


def field():
    B["field"]()
    assert B["norm"](u7)==1
    def prod(x,y):
        return complex_mul(x,y,mul16)
    d6 = tuple(c+B["zero8"] for c in delta6)
    assert prod(prod(delta,delta),(u7,zero16))==prod(d6,rot16(u7))
    a = (one16,zero16)
    for _ in range(16):
        a = prod(rho5(a),delta)
    assert a == (zero16,one16)
    bar = invol(delta)
    assert prod(bar,invol(rho5(bar)))==(one16,zero16)
    print("Degree-64 rotation, norm and reflection identities verified.")


def mul(a,b):
    # Q(t,w,v), v^2 = gamma6.
    r = add(mul16(a[:16],b[:16]),mul16(gamma6,mul16(a[16:],b[16:])))
    s = add(mul16(a[:16],b[16:]),mul16(a[16:],b[:16]))
    return r+s


def conj(a):
    return a[:16]+scale(a[16:],-1)


def norm(a):
    d = mul(conj(a),a)
    assert d[16:] == zero16
    return B["norm"](d[:16])


def inv(a):
    b = conj(a)
    d = mul(a,b)
    b = mul(b,B["inv"](d[:16])+zero16)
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


def rotated(x):
    a,b = rot16(x[:16])
    c,d = rot16(x[16:],delta6)
    return a+c,b+d


def translate(P):
    a,b = rotated(P[0])
    # The coefficient for the image of sqrt(gamma) lies in B5(i).
    k = tuple(z+zero16 for z in delta)
    c,d = complex_mul(k,rotated(P[1]),mul)
    return chord(a,c,mul(d,inv(b)),scale(a,2))


def point():
    u = (-86,99,69,181,38,42,85,18,82,53,134,-70,24,-45,10,-26,
         -120,9,-92,-185,92,-65,-60,103,9,-24,109,65,-38,99,55,-90)
    v = (-156,108,-10,36,-22,-46,2,4,12,-150,-18,-146,-38,40,40,62,
         -8,60,-74,84,266,-134,-36,114,-40,-166,-92,-72,-50,10,44,34)
    e = (-1360012,1627536,-1362852,1072620,-541620,245588,303544,-517880,
         -3038340,2436208,-1505896,790616,131764,-953772,1280718,-1538808,
         -139224,126768,-146556,-167764,248212,-197592,127720,6864,
         -21516,-152188,351620,-212404,348192,-224578,145148,-157826)
    a = inv(v)
    R = check((mul(u,a),mul(e,mul(a,a))))
    # t,w,v have valuations 4,2,1 in B6.
    def order(x):
        return min(32*((n & -n).bit_length()-1)+4*(j%8)+2*((j//8)%2)+j//16
                   for j,n in enumerate(x) if n)
    assert order(u)-order(v) == -35
    print("Relative point verified. Formal depth 35.")
    return R


def points():
    R = point()
    seq = [plus(R,R),translate(R)]
    for _ in range(2,16):
        x,z = seq[-2]
        seq.append(plus(translate(seq[-1]),(x,scale(z,-1))))
    return [R]+seq[1:]



def arguments():
    # u is the Hensel lift of 115 at 389. Each row gives f, j, u,
    # a,b,c,d with ad-bc=1, Fricke divisor h and (x,y,r) for (x+iy)/r.
    rows = (
        (64,8,413105867297840760950,31151289604,-1570798786055,
         1283256135,-64707984956,389,105,16,1556),
        (64,9,135687786275811331214648,213373660774,-9084794908355,
         499186636515,-21253833286076,1,673,16,1556),
        (128,8,413105867297840760950,14292388667,-1441382816143,
         15575644802,-1570798786055,1,10441,128,11281),
        (128,9,135687786275811331214648,106686830387,-9084794908355,
         499186636515,-42507666572152,1,673,16,3112),
    )
    for f,j,u,a,b,c,d,h,x,y,r in rows:
        m = 389**j
        assert u%389 == 115 and (u*u+1)%m == 0
        assert a*d-b*c == 1
        assert (h==1 and c%389==0) or (h==389 and a%389==0)
        p,q = f*u,f
        v,z = c*p+d*m,c*q
        den = h*(v*v+z*z)
        assert (r*((a*p+b*m)*v+a*q*z)-den*x)%(den*r) == 0
        assert r*q*m == y*den and y*389 >= 2*r
    assert 4*314*31 > 389*100
    assert 64*31**32768*2**1400 < 32**32768
    assert 32*266*2*3*5 < 2**18
    assert 2*2974 < 7*973
    assert 32*(19*694+8000) < 1100*693
    print("All four CM arguments, tail and height thresholds verified.")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    field()
    arguments()
    seq = points()
    print("All sixteen basis points verified.")
