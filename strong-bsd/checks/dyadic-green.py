"""Integer disk arithmetic for dyadic-green.md."""
from math import isqrt, factorial
from fractions import Fraction as Q


def exp_up(t):
    assert 0<=t<38
    return 1+int(sum(t**j/factorial(j) for j in range(181))+2*t**181/factorial(181))


def mul(a,b):
    x,y = a
    X,Y = b
    return x*X-y*Y, x*Y+y*X


def sum4(a,b,c,d):
    return a[0]+b[0]+c[0]+d[0], a[1]+b[1]+c[1]+d[1]


def scale(a,n):
    return a[0]*n, a[1]*n


def length(a):
    return isqrt(a[0]*a[0]+a[1]*a[1])


def diskstep(A,B,r,s):
    # The two input disks have Gaussian integer centers A,B and radii r,s.
    a,b = length(A)+1,length(B)+1
    c,d = a+r,b+s
    x,y,z = mul(A,A),mul(B,B),mul(A,B)
    F = sum4(mul(x,x),scale(mul(x,y),4),scale(mul(y,z),-2),scale(mul(y,y),3))
    G = sum4(scale(mul(x,z),4),scale(mul(x,y),4),scale(mul(y,z),-8),mul(y,y))
    u4,v4,st = c**4-a**4,d**4-b**4,c*c*d*d-a*a*b*b
    u3,v3 = c**3*d-a**3*b,d**3*c-b**3*a
    return F,G,u4+4*st+2*v3+3*v4,4*u3+4*st+8*v3+v4


def first(a,b,c):
    # Taylor expansion at (a+ib,c), first coordinate radius sqrt(2).
    p,q = a*a-b*b,2*a*b
    r0,s0 = a*p-b*q,a*q+b*p
    F1 = 4*r0+8*a*c*c-2*c**3,4*s0+8*b*c*c
    G1 = 12*p*c+8*a*c*c-8*c**3,12*q*c+8*b*c*c
    def k(x,y):
        return 1+isqrt(2*(x*x+y*y))
    A,B,_,_ = diskstep((a,b),(c,0),0,0)
    r = k(*F1)+2*(1+length((6*p+4*c*c,6*q)))+8*k(a,b)+4
    s = k(*G1)+2*(1+length((12*a*c+4*c*c,12*b*c)))+8*k(c,0)
    return A,B,r,s


def check():
    bounds = [(exp_up(32+r*Q(83,1000)),exp_up(32-r*Q(254,1000)))
              for r in (64,16,4,1)]
    total = [0,0,0,0,0]

    def cell(x,y,d):
        total[4] += 1
        u = isqrt(x*x+y*y)+3
        v = isqrt((x-d)**2+y*y)+3
        w = isqrt((2*x-d)**2+4*y*y)+4
        target = d**46*(u**4*v*w**4)**2
        A,B,r,s = (x,y),(d,0),2,0
        for j,(cf,cg) in enumerate(bounds):
            p = 64>>(2*j)
            if ((length(A)>r and (length(A)-r)**p>=cf*target)
                or (length(B)>s and (length(B)-s)**p>=cg*target)):
                total[j] += 1
                return
            if j==0:
                A,B,r,s = first(x,y,d)
            elif j<3:
                A,B,r,s = diskstep(A,B,r,s)
        if d>2**18:
            raise ArithmeticError((x,y,d))
        for a in (-1,1):
            for b in (-1,1):
                cell(2*x+a,2*y+b,2*d)

    for x in (-3,-1,1,3):
        for y in (1,3):
            cell(x,y,1)
    assert total==[134,1416,11733,4803,24112]
    print("certified per iteration and total cells visited",total)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    check()
