"""Finite arithmetic for marked-59-calibration.md. Requires cypari2.

PARI supplies Tate reduction, the original Hecke list and a bounded
rational point enumeration.  Rounded analytic operations below are all
on integers, with the error bounds given in the note.
"""
from fractions import Fraction
from math import gcd, isqrt, prod

from cypari2 import Pari


pari = Pari()
pari.allocatemem(64 << 20,512 << 20,silent=True)
pari("default(nbthreads,1)")
BASE = pari.ellinit([0, -27, 0, 170, 0])
BAD = (2, 5, 7, 17)
S = 2**144


def atan_inv(m):
    a = sum(Fraction((-1)**j, (2*j+1)*m**(2*j+1)) for j in range(80))
    return a, a+Fraction(1, 161*m**161)


def scaled_pi():
    a, b = atan_inv(5)
    c, d = atan_inv(239)
    x = int((16*a - 4*d)*S)
    assert int((16*b - 4*c)*S) == x
    return x


PI = scaled_pi()


def period(a, b):
    x = isqrt(a*S*S)
    y = isqrt(b*S*S)
    for _ in range(6):
        x, y = (x+y)//2, isqrt(x*y)
    assert 0 <= x-y <= 2**30
    return PI*S//x


def exp_minus(t):
    v = u = S
    for j in range(1, 49):
        u = (-u*t)//(S*j)
        v += u
    return v


def near_log(a, b):
    assert b <= a <= 2*b
    z = (a-b)*S//(a+b)
    u, total = z, 0
    for j in range(64):
        total += u//(2*j+1)
        u = u*z*z//(S*S)
    return 2*total


LOG_TWO = near_log(2, 1)


def log_ratio(a, b):
    n = 0
    while a > 2*b:
        b *= 2
        n += 1
    return n*LOG_TWO + near_log(a, b)


def e1_part(t):
    v, u = 0, S
    for j in range(1, 129):
        u = (-u*t)//(S*j)
        v += u//j
    return v


E1_16 = e1_part(16*S)


def folded(d, conductor, base_list):
    x = isqrt(4*PI*PI//conductor)
    assert S//200 < x < S//50
    z = exp_minus(x)
    assert 0 < z < S
    p = S
    g = dg = val = der = 0
    count = 32*S//x
    assert count <= len(base_list)
    for n in range(1, count+1):
        an = base_list[n-1] * int(pari.kronecker(d, n))
        t = n*x
        p = p*z//S
        g += an*p
        dg += (an*p*(S-t))//S
        val += (2*an*p)//n
        if t <= 16*S and an and d != 40:
            integral = log_ratio(16*S, t)+E1_16-e1_part(t)
            der += (2*an*integral)//n
    if d == 40:
        assert 10*S < g < 11*S
        assert 2376*S < 1000*val < 2378*S
        w = period(17, 7)
        assert 1599*w < 100*val*isqrt(40*S*S)//S < 1601*w
    elif d == -7:
        assert -19*S < dg < -18*S
        assert 5485*S < 1000*der < 5488*S
    elif d == -280:
        assert -9*S < dg < -8*S
        assert 11678*S < 1000*der < 11681*S
    print("D", d, "terms", count, "Fricke test (milli)",
          (g if d == 40 else dg)*1000//S, "folded (milli)",
          (val if d == 40 else der)*1000//S)
    return val if d == 40 else der


def local_data(d, A, B, exponents, components, traces):
    curve = pari.ellinit([0, 0, 0, A, B])
    m = d if d == -7 else d//4
    assert (A, B) == (-73*m*m, 72*m**3)
    local = [curve.elllocalred(q) for q in BAD]
    assert tuple(int(r[0]) for r in local) == exponents
    assert tuple(int(r[3]) for r in local) == components
    assert all(list(r[2]) == [1, 0, 0, 0] for r in local)
    assert tuple(int(curve.ellap(q)) for q in BAD) == traces
    for q, a in zip(BAD, traces):
        assert a == int(BASE.ellap(q))*int(pari.kronecker(d, q))
    assert int(curve.ellcard(3)) == 4 and int(curve.ellcard(11)) % 3
    conductor = prod(q**e for q, e in zip(BAD, exponents))
    return curve, conductor


def dup(a, b, A, B):
    return (a**4-2*A*a*a*b*b-8*B*a*b**3+A*A*b**4,
            4*b*(a**3+A*a*b*b+B*b**3))


def gcd_bound(A, B):
    assert A < 0 and (8*B)**2 < 4*(-2*A)*(A*A-1)
    factors = []
    for p in BAD:
        roots, power = [0], 1
        while roots:
            nxt = p*power
            roots = [x+power*i for x in roots for i in range(p)
                     if all(u % nxt == 0 for u in dup(x+power*i, 1, A, B))]
            power = nxt
        factors.append(power//p)
    return factors


def point_height(point, A, B):
    x = Fraction(str(point[0]))
    a, b = x.numerator, x.denominator
    for _ in range(5):
        a, b = dup(a, b, A, B)
        g = gcd(a, b)
        a, b = a//g, b//g
    return log_ratio(max(abs(a), abs(b)), 1)//4**5


def height_check(d, curve, A, B, pt, folded_value):
    g = gcd_bound(A, B)
    assert g == ([4, 25, 7**6, 17**2] if d == -7 else [64, 5**6, 7**6, 17**2])
    assert max(1+2*abs(A)+8*abs(B)+A*A, 4*(1+abs(A)+abs(B)), prod(g)) < 2**46
    assert curve.ellisoncurve(pt)
    h = point_height(pt, A, B)
    low, high = ((4180, 4200) if d == -7 else (7040, 7060))
    assert low*S < 1000*h < high*S
    points = list(curve.ellratpoints(200000))
    small = [p for p in points if p[1] != 0]
    assert len(small) == (8 if d == -7 else 4)
    assert all(low*S < 1000*point_height(p, A, B) < high*S for p in small)
    w = period(17, 10)*S//isqrt((7 if d == -7 else 70)*S*S)
    c = 32 if d == -7 else 128
    assert 999*c*w*h < 8000*folded_value*S < 1001*c*w*h
    print("D", d, "gcd factors", g, "bounded nontorsion candidates",
          len(small), "height (milli)", 1000*h//S)


def companion(d, conductor, target):
    m = abs(d if d == -7 else d//4)
    z = isqrt(4*PI*PI//(111**2*conductor))
    assert S//21000 < z < S//6000
    count = 21*S//z
    char = [int(pari.kronecker(-111*d, n)) for n in range(111*abs(d))]
    x = exp_minus(z)
    p = S
    total = 0
    for n, an in enumerate(BASE.ellan(count), 1):
        p = p*x//S
        total += 2*int(an)*char[n % len(char)]*p//n
    w = period(17, 7)
    assert abs(total*isqrt(111*m*S*S)//S-target*w) < w//100
    print("D", d, "companion terms", count, "rounded period ratio", target)


def kummer(x, roots):
    if x is None:
        return [1, 1, 1]
    return [x-r if x != r else prod(x-a for a in roots if a != r) for r in roots]


def square(x):
    if x < 0:
        return False
    x = Fraction(x)
    return isqrt(x.numerator)**2 == x.numerator and isqrt(x.denominator)**2 == x.denominator


def field_bases():
    for gens, roots in [([1, 8], [0, 10, 17]),
                        ([65, Fraction(-20795, 810)], [-56, -7, 63])]:
        vectors = [kummer(x, roots) for x in gens]
        for i in range(4):
            for x in [None]+roots:
                v = kummer(x, roots)
                for j in range(2):
                    if i & (1 << j):
                        v = [a*b for a, b in zip(v, vectors[j])]
                trivial = all(square(a) or square(10*a) for a in v)
                assert trivial == (i == 0 and x is None)
        print("field basis tests", roots, "passed 16")


def euler_test():
    assert [int(pari.kronecker(-111, q)) for q in BAD] == [1, 1, 1, 1]
    assert [int(pari.kronecker(40, q)) for q in (3, 7, 11, 17)] == [1, -1, -1, -1]
    counts = {}
    for q in range(3, 400):
        if not pari.isprime(q) or q in BAD:
            continue
        a = int(BASE.ellap(q))
        u, v = [int(pari.kronecker(d, q)) for d in (40, -7)]
        x = Fraction(1, q*q)
        def factor(sign):
            return 1-sign*a*x+q*x*x
        quotient = factor(v)*factor(u*v)/(factor(1)*factor(u))
        assert quotient == ((factor(-1)/factor(1))**2 if (u, v) == (1, -1) else 1)
        counts[u, v] = counts.get((u, v), 0)+1
    assert len(counts) == 4
    print("good Euler tests", sorted(counts.items()))


def main():
    cases = [
        (40, -7300, 72000, (6, 2, 1, 1), (4, 4, 2, 2), (0, 0, 1, 1), None),
        (-7, -3577, -24696, (5, 1, 2, 1), (2, 2, 4, 2), (0, 1, 0, 1),
         [65, 132]),
        (-280, -357700, -24696000, (6, 2, 2, 1), (4, 4, 4, 2),
         (0, 0, 0, -1), [pari(-20795)/81, pari(5165875)/729])
    ]
    base_list = list(map(int, BASE.ellan(6500)))
    for d, A, B, exponents, components, traces, pt in cases:
        curve, conductor = local_data(d, A, B, exponents, components, traces)
        value = folded(d, conductor, base_list)
        if pt:
            height_check(d, curve, A, B, pt, value)
            companion(d, conductor, 64 if d == -7 else 256)
    field_bases()
    euler_test()
    assert Fraction(4, 6)*Fraction(49, 48) == Fraction(49, 72)


if __name__ == "__main__":
    main()
