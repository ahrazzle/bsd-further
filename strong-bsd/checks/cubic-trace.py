"""Exact modular degree and residual cubic trace certificate.

Requires cypari2 and PARI. No curve or field tables.
"""
from fractions import Fraction
from math import gcd
from pathlib import Path
import re

from cypari2 import Pari

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

p = Pari()
p("default(nbthreads,1)")
p.allocatemem(64_000_000, silent=True)

# Two integral primitive modular symbols, normalized on closed paths.
M = p.msinit(1088, 2, 0)
lines = []
for sign in (1, -1):
    v = p.matker(p.msstar(M)-sign)
    for q, aq in [(2, 0), (3, -2), (5, -4)]:
        v = v*p.matker((p.mshecke(M, q)-aq)*v)
    assert len(v) == 1
    lines.append(p.mslattice(M, v)[0])
assert p.mseval(M, lines[0], [p("oo"), 0]) == 0


def residue_rows(prime, mod):
    return [(1, j) for j in range(mod)]+[(j, 1) for j in range(0, mod, prime)]


def lift(a, b):
    return (a+64*((b-a)*pow(64, -1, 17) % 17)) % 1088


def cusp(a, b):
    return p(a)/b if b else p("oo")


tot = p(0)
n = 0
for c0, d0 in residue_rows(2, 64):
    for c1, d1 in residue_rows(17, 17):
        c = lift(c0, c1) or 1088
        d = lift(d0, d1)
        while gcd(c, d) != 1:
            d += 1088
        a = pow(d, -1, c)
        b = (a*d-1)//c
        assert a*d-b*c == 1
        inf, zero, one = cusp(a, c), cusp(b, d), cusp(a+b, c+d)
        x, y = (p.mseval(M, s, [inf, zero]) for s in lines)
        u, v = (p.mseval(M, s, [inf, one]) for s in lines)
        tot += x*v-y*u
        n += 1
assert n == 1728 and abs(tot) == 6*192
cols = (n+1)*(384+1)
terms = 2*n*384+384+2*n
assert cols == 665665 and terms == 1330944
assert 2*terms*15+(384+n+terms)*5 < 47_000_000
assert cols*(47_000_000+15) < 4*10**13
assert 14**2*5*10**13 < 10**16
print("Primitive symbols and Farey triangles give modular degree", abs(tot)//6)

# The cubic field and the positive unit obstructed modulo four.
D = -247
g = p("t^3+t-3")
t = p.Mod(p("t"), g)
F = p.bnfinit(g)
assert p.bnfcertify(F) == 1 and not len(F.bnf_get_cyc())
assert p.nfdisc(g) == D and p.polsturm(g) == 1
for q in (2, 17):
    assert p.kronecker(D, q) == 1 and p.polisirreducible(p.Mod(g, q))
unit = F.bnf_get_fu()[0]
positive = p.norm(unit)*unit
assert any(int(i) % 4 for i in p.nfalgtobasis(F, positive**7-1))
assert p.kronecker(D, 3) == -1
print("Cubic discriminant, class group, inert primes and positive unit checked")

# Real oriented coset and the algebraic trace-zero point.
def reduced(form):
    return tuple(int(x) for x in p.qfbred(form)[:3])


gen = p.qfbprimeform(D, 2)
classes = {reduced(gen**i): i for i in range(6)}
assert len(classes) == p.qfbclassno(D) == 6
src = Path(__file__).with_name("cubic-log.cc").read_text()
forms = [(2, -131), (16, -8835)]
assert [(int(i), int(j)) for i, j in re.findall(r"\{(\d+),(-?\d+)\}", src)] == forms
seen = []
for k, b in forms:
    C, rem = divmod(b*b-D, 4352*k)
    assert rem == 0 and (b+131) % 2176 == 0 and gcd(1088*k, b, C) == 1
    a = classes[reduced(p.Qfb(1088*k, b, C))]
    assert a == classes[reduced(p.Qfb(1088*C, b, k))]
    seen.append(a)
assert sorted(seen) == [2, 5]
x = (-2441*t*t-2978*t-5526)/247
y = (216-107*x)/247
assert "(-2441*t*t - 2978*t - 5526)/247" in src
assert D*y*y == x**3+x**2-25*x+39
assert list(p.Vec(p.minpoly(x))) == [247, 11696, -52399, 56289]
assert 247+11696+52399+56289 < 121000
print("Six class forms, two oriented CM entries, rational line and anti-point checked")

# Weighted moment at 89, and an independent rational twist point at 37.
roots = [p.Mod(j, 89) for j in (51, 61, 66)]
r = p.Mod(38, 89)
assert r*r == D
for i, z in enumerate(roots):
    assert z**3+z == 3
    assert (-z-r/(3*z*z+1))/2 == roots[(i+1) % 3]
E89 = p.ellinit([0, 1, 0, -25, 39], 89)
assert p.ellcard(E89) == 96
points = [[p.subst(x.lift(), "t", z), r*p.subst(y.lift(), "t", z)] for z in roots]
assert all(p.ellisoncurve(E89, P) for P in points)
moment = p.elladd(E89, points[1], p.ellmul(E89, points[2], 2))
assert list(p.lift(p.ellmul(E89, moment, 32))) == [35, 30]
A = p.ellinit([0, D, 0, -25*D**2, 39*D**3])
R = [p(3209735061871)/449991369, p(5556799127818123640)/9545666910597]
assert p.ellisoncurve(A, R)
A37 = p.ellinit(A[:5], 37)
assert p.ellcard(A37) == 30
assert list(p.lift(p.ellmul(A37, R, 10))) == [29, 27]
print("Cubic moment and rational twist class are both nonzero modulo three")

# The only remaining possible prime divisors of the rank-one index.
for ell, q, r0, ts, order, answer in [
        (2, 227, 52, [59, 71, 97], 242, [3, 0]),
        (5, 71, 26, [24, 51, 67], 80, [41, 65]),
        (7, 251, 2, [82, 183, 237], 280, [63, 236])]:
    r0 = p.Mod(r0, q)
    assert r0*r0 == D
    E0 = p.ellinit([0, 1, 0, -25, 39], q)
    assert p.ellcard(E0) == order and order % ell == 0 and order % (ell*ell)
    P = []
    for z0 in ts:
        z = p.Mod(z0, q)
        assert z**3+z == 3
        P.append([p.subst(x.lift(), "t", z), r0*p.subst(y.lift(), "t", z)])
    S = p.ellsub(E0, P[0], P[1])
    assert list(p.lift(p.ellmul(E0, S, order//ell))) == answer
print("Primitive anti-lattice at two, three, five and seven checked")

# Rational calibration and two-descent on the twist.
red = p.ellglobalred(A)
assert red[0] == 66377792 == 1088*247**2 and red[2] == 64 and p.ellrootno(A) == -1
assert [int(p.elllocalred(A, q)[3]) for q in (2, 13, 17, 19)] == [4, 4, 1, 4]
assert (R[0]+741)/247 == (p(5*7*29*59*2)/21213)**2
xx = Fraction(-3209735061871, 449991369*247)
for _ in range(3):
    xx = (xx**4+50*xx**2-312*xx+469)/(4*xx**3+4*xx**2-100*xx+156)
height = max(abs(xx.numerator), xx.denominator)
assert Fraction(2719, 1000)**1428 < height < Fraction(2718, 1000)**1430
for q in (13, 19):
    assert p.kronecker(2, q) == -1 and p.kronecker(17, q) == 1
assert p.kronecker(-1, 13) == 1 and p.kronecker(-1, 19) == -1
assert (-127) % 8 == 1 and p.isfundamental(-127)
assert all(p.kronecker(-127, q) == 1 for q in (13, 17, 19))
assert p.mseval(M, lines[0], [p("oo"), p(7)/1088]) == -1
symbol = p("(M,v,d)->sum(a=1,(d-1)/2,"
           "if(gcd(a,d)==1,kronecker(a,d)*mseval(M,v,[oo,a/d]),0))")
assert symbol(M, lines[0], 127*247) == 64
print("Twist local factors, rational generator, height and central value 64 checked")

# Logarithm separation for the cubic comparison.
scale, rounded = 10**25, 1311391194025319132604809
assert all(str(k) in src for k in (scale, rounded))
mat = p.matrix(2, 2, [1, 0, rounded, scale])
change = p("[3255200989719,-2324059086164;-426884191270,304775061999]")
assert p.matdet(change) == 1
adj = p.matadjoint(mat*change)
assert max(sum(abs(int(adj[i, j])) for j in range(2)) for i in range(2))*10**11 < scale
print("No nonzero cubic logarithm vector of sup norm at most 10^11")
