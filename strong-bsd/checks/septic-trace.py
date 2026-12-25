"""Exact certificate for the septic class field and anti-lattice.

Requires cypari2 and PARI with assertions enabled.
"""
from fractions import Fraction
from math import lcm
from pathlib import Path
import re

from cypari2 import Pari

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
p = Pari()
p("default(nbthreads,1)")
p.allocatemem(64_000_000, silent=True)

g = p("t^7-t^6+t^5+3*t^3-t^2+3*t+1")
t = p.Mod(p("t"), g)
r = p.Mod(p("x"), p("x^2+151"))
U = (6, [2, 1, 2, -1, 0, 1])
V = (906, [-56, 47, -26, 13, -30, 5])
X = (9362151, [-41424479, 48339887, -91702014, 12911454,
               -31327311, 29259115, -25726421])
Y = (352007515449, [-240421774745, -162656407966, -180097238208,
                    -49144208385, 34788588204, -56694921674, -26774800616])


def value(poly, t0):
    den, coeff = poly
    z = 0
    for c in reversed(coeff):
        z = z*t0+c
    return z/p(den)


def next_t(t0, r0):
    return value(U, t0)+r0*value(V, t0)


def point(t0, r0):
    return [value(X, t0), r0*value(Y, t0)]


def polynomial(z):
    coeff = list(p.Vecrev(z.lift()))
    den = lcm(*(int(p.denominator(c)) for c in coeff))
    return [int(c*den) for c in coeff]+[den]


def add_distinct(P, Q):
    x, y = P
    u, v = Q
    assert x != u
    m = (v-y)/(u-x)
    j = m*m-1-x-u
    return [j, m*(x-j)-y]


assert p.polisirreducible(g) and p.polsturm(g) == 1
assert p.nfdisc(g) == -151**3
F = p.bnfinit(g)
assert p.bnfcertify(F) == 1 and not len(F.bnf_get_cyc())
for q in (2, 17):
    assert p.polisirreducible(p.Mod(g, q))
units = [u*p.norm(u) for u in F.bnf_get_fu()]
assert len(units) == 3
for mask in range(1, 8):
    w = 1
    for i in range(3):
        if mask >> i & 1:
            w *= units[i]
    assert any(int(c) % 4 for c in p.nfalgtobasis(F, w**127-1))
print("Septic field, inert primes, class group and three positive units checked")

roots = [t]
for _ in range(7):
    roots.append(next_t(roots[-1], r))
assert roots[1] != t and roots[-1] == t and roots[-2] == next_t(t, -r)
assert all(p.subst(g, "t", z) == 0 for z in roots)
points = [point(z, r) for z in roots[:-1]]
assert all(y*y == x**3+x*x-25*x+39 for x, y in points)
total = points[0]
for B in points[1:6]:
    total = add_distinct(total, B)
assert total[0] == points[6][0] and total[1] == -points[6][1]
xs = [points[0][0]]
for j in (1, 2):
    xx = add_distinct(points[j], points[-j])[0]
    assert xx.lift().poldegree("x") == 0
    xs.append(xx.lift().polcoef(0, "x"))
print("Dihedral generator, actual orbit, equation and group trace checked")

# Elementary bounds on the index and simultaneous linear tests.
x = xs[0]
for _ in range(2):
    x = (x**4+50*x*x-312*x+469)/(4*x**3+4*x*x-100*x+156)
h = p.minpoly(x)
coeff = list(p.Vec(h))
assert len(coeff) == 8 and all(p.denominator(z) == 1 for z in coeff)
total = sum(abs(int(z)) for z in coeff)
lower = Fraction(2718, 1000)
upper = Fraction(2719, 1000)
assert total < lower**466 and 832 < lower**7
assert (Fraction(466, 7)+Fraction(7, 3))/16 < Fraction(44, 10)
assert 2**100 > upper**69 and 3**100 > upper**109 and 151 > upper**5
minimum = Fraction(54, 100)
assert (5*Fraction(69, 100)/3+(2*Fraction(109, 100)+5)/7)/4 > minimum
assert minimum**3/4 > Fraction(1, 32)
assert 49*(Fraction(44, 10)/3)**3*32 < 71**2
assert [q for q in map(int, p.primes(20)) if q < 71 and
        (q**3 < 71 or q == 7 or q % 7 in (1, 6))] == [2, 3, 7, 13, 29, 41, 43]
print("Duplication upper bound and index below 71 checked")

cases = [
    (2, 347, 314, 21, 14, [1, 0, 0, 0, 1, 1, 1]),
    (3, 167, 156, 31, 4, [1, 2, 2, 0, 0, 2, 2]),
    (7, 251, 280, 32, 10, [1, 6, 1, 3, 1, 2, 0]),
    (13, 167, 156, 31, 4, [1, 10, 0, 12, 12, 2, 2]),
    (29, 10337, 10324, 654, 2562, [1, 8, 11, 8, 25, 0, 5]),
    (41, 3413, 3444, 437, 1680, [1, 19, 40, 32, 35, 26, 11]),
    (43, 6691, 6622, 2032, 1349, [1, 40, 26, 10, 27, 14, 11]),
]
for ell, q, count, t0, r0, multiples in cases:
    assert p.isprime(q)
    E = p.ellinit([0, 1, 0, -25, 39], q)
    assert p.ellcard(E) == count and count % ell == 0 and count % (ell*ell)
    z = p.Mod(t0, q)
    s = p.Mod(r0, q)
    assert s*s == -151
    Q = []
    for j in range(7):
        assert p.subst(g, "t", z) == 0
        B = point(z, s)
        assert p.ellisoncurve(E, B)
        Q.append(p.ellmul(E, B, count//ell))
        z = next_t(z, s)
    assert z == t0 and len(Q[0]) == 2
    assert all(Q[j] == p.ellmul(E, Q[0], multiples[j]) for j in range(7))
    if ell == 7:
        moment = p.ellmul(E, Q[0], sum(j*m for j, m in enumerate(multiples)))
        assert list(p.lift(moment)) == [198, 25]
    if ell == 2:
        multiples = [v-multiples[j-1] for j, v in enumerate(multiples)]
    rows = [[multiples[j], multiples[j-1]+multiples[(j+1) % 7],
             multiples[j-2]+multiples[(j+2) % 7]] for j in range(7)]
    matrix = p.matrix(7, 3, sum(rows, []))
    assert p.matrank(p.Mod(matrix, ell)) == 3
print("Seven prime tests and the nonzero residual moment at seven checked")

# CM form and input to the logarithm separation.
gen = p.qfbprimeform(-151, 2)
assert p.qfbclassno(-151) == 7 and p.qfbred(gen) != p.qfbred(gen**0)
assert (-1133)**2+151 == 4*5440*59
assert p.qfbred(p.Qfb(5440, -1133, 59)) == p.qfbred(gen**3)
assert p.qfbred(p.Qfb(1088*59, -1133, 5)) == p.qfbred(gen**3)
src = Path(__file__).with_name("septic-log.cc").read_text()
for name, z in zip(("plain", "first_pair", "second_pair"), xs):
    block = src.split("const SepticPolynomial "+name+" = {")[1].split("};")[0]
    assert [int(s) for s in re.findall(r'"(-?\d+)"', block)] == polynomial(z)
scale = 10**48
rounded = [417588368281454568946070485780515129194599175317,
           112047587574987460493426788987505421820422415595,
           18196573134502182648324465122102934757373902408]
assert all(str(j) in src for j in rounded+[scale])
mat = p.matrix(4, 4, [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]+rounded+[scale])
change = p("[191460706783,-13912728623,590784822808,802070662094;"
           "-342734869408,-632563292284,-739656347945,468474779721;"
           "-268120076427,659408637398,-248111211584,567813422885;"
           "-36670282261,64688007037,-159313386933,-397759106414]")
assert p.matdet(change) == -1
adj = p.matadjoint(mat*change)
assert max(sum(abs(int(adj[i, j])) for j in range(4)) for i in range(4))*10**11 < scale
print("Oriented CM form and no nonzero logarithm vector of sup norm at most 10^11")
