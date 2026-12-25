"""Finite height and quadratic-field checks for dyadic-quartic.md."""
from fractions import Fraction as F
from math import isqrt, factorial


def add(x,y):
    return x[0]+y[0], x[1]+y[1]


def mul(x,y):
    a,b=x
    c,d=y
    return a*c-2*b*d, a*d+b*c


def norm(x):
    return x[0]**2+2*x[1]**2


def div(x,y):
    return mul(x, (F(y[0],norm(y)),-F(y[1],norm(y))))


def value(x):
    # D(x) = 4x^3 + 4x^2 - 8x + 1
    z=(4,0)
    for a in (4,-8,1):
        z=add(mul(z,x),(a,0))
    return z


def sqrtq(a):
    if a<0:
        return None
    f=F(a)
    y=F(isqrt(f.numerator),isqrt(f.denominator))
    return y if y*y==f else None


def square(x):
    m=sqrtq(norm(x))
    return (m is not None and sqrtq((m+x[0])/2) is not None
            and sqrtq((m-x[0])/4) is not None)


def height():
    S=[(a,b) for a in range(-2,3) for b in range(-1,2) if a*a+2*b*b<=4]
    X={div(u,v) for u in S for v in S if v!=(0,0)}
    assert len(X)==39
    assert not any(square(div(value(x),(0,1))) for x in X)
    x=(-2,-F(1,4))
    w=(F(1,2),-F(7,4))
    assert value(x)==mul((0,1),mul(w,w))
    assert x==div((-1,4),(0,-2))
    assert norm((-1,4))==33 and norm((0,-2))==8
    # Verify both Bezout identities by equality at 8 distinct arguments,
    # more than the degree (at most seven).
    for t in range(8):
        f=t**4+4*t*t-2*t+3
        g=4*t**3+4*t*t-8*t+1
        assert (-48*t*t-32*t+144)*f+(12*t**3-4*t*t+40*t-43)*g==389
        f=1+4*t*t-2*t**3+3*t**4
        g=4*t+4*t*t-8*t**3+t**4
        assert (66*t**3-520*t*t+188*t+389)*f+(-198*t**3+108*t*t-212*t-47)*g==389
    assert 48+32+144+12+4+40+43 < 5*389
    assert 66+520+188+389+198+108+212+47 < 5*389
    print("Both height identities, 39 small coordinates and the explicit point passed.")


def estimates():
    # Rough period bounds from the three cubic roots and the AGM.
    for u,v in ((90,91),(13,14),(-205,-204)):
        assert value((F(u,100),0))[0]*value((F(v,100),0))[0]<0
    assert 29600<173**2 and 85**2<7600<7800<89**2 and 146**2<21700<21900<148**2
    assert 2*F(314,100)**2/(F(173+89,200)*F(173+148,200))>9
    assert 2*F(22,7)**2/(F(85,100)*F(146,100))<17
    # Truncation at 2^18. Use 3.14 < pi and 2.71 < e < 11/4.
    assert F(314,100)**2*2**18 > 20**2*16*389
    e=F(271,100)
    assert sum(F(1,factorial(i)) for i in range(7))>e
    assert e**7>2**10
    assert 8*512*15**3/e**20 * F(100,99)<F(1,20)
    assert 2*F(16,15)**3/e**8<F(1,100)
    assert sum(F(1,factorial(i)) for i in range(5)) + F(1,120)*F(6,5) < F(11,4)
    assert F(11,4)**3<5**2
    assert e**3>17 and e**4>33
    assert (19-F(1,20))/17>1 and (20+F(1,20))/9<F(9,4)
    print("Period area between 9 and 17, tail below 1/20, height between 1 and 9/4.")


if __name__ == "__main__":
    height()
    estimates()
