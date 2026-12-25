"""Rational cutoffs for the character products in dyadic-eighth.md."""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("run with assertions enabled")
pi = Q("3.14159")
e = Q("2.718")
area = Q("9.73")
h8 = Q("33.49")*4/area
assert h8<Q("13.77") and h8**2<239*Q("1.477")**2

def tail():
    # The Bessel arguments at 2^27 and 2^28. Use the upper bound pi < 22/7
    # for the square-root prefactors.
    a,b = Q("14.4"),Q("20.35")
    assert pi*pi*2**27>128**2*389*a*a
    assert pi*pi*2**28>128**2*389*b*b
    assert 22 < 7*2*a*Q("0.331")**2
    assert 22 < 7*2*b*Q("0.282")**2
    s1 = 28939102*4*Q("0.331")/(11585*e**14*Q("1.4"))
    s2 = 4*Q("1.6")*2*16384*22*Q("0.282")/(e**20*Q("1.35"))*Q(100,99)
    assert s1+s2<Q(1,250)
    assert 11585**2 < 2**27
    print("tail rounded for display",float(s1+s2))


def row(r,depth,step,k,moment,power,bound,cap):
    assert r in (8,16,32)
    # Check squares of the covolume bounds to avoid square roots.
    var = 2 if r==32 else 4
    squared = Q(2)**power*(var*moment/area)**r
    assert squared < bound**2
    h = Q(1,2)+10*Q("1.098")/(32*128)+Q("0.693")*27*depth/2048
    c = Q("0.693")*23*step/2048
    b = h+(1-Q(1,2**k))*c
    top = bound*(h+k*c)/b*factorial(r//2+1)*(2/(pi*b))**(r//2)
    assert top < cap
    print("rank",r,"integer upper bound",int(top))


if __name__=="__main__":
    tail()
    row(32,47,4,3,Q("20.10"),21,10438218000000,562*10**22)
    row(16,51,8,3,Q("27.48"),15-20,46896027,432*10**9)
    row(8,51,16,2,Q("32.68"),7-10,Q("11517.87"),204617)
