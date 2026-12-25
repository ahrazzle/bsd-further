"""Certificate for the discriminant -119 descent. Requires cypari2.

Use --coefficients to stream PARI's a_n to marked-59-five.cc.
"""
from fractions import Fraction
from pathlib import Path
import re
import sys

from cypari2 import Pari


if not __debug__:
    raise SystemExit("Run with assertions enabled.")
p = Pari()
p("default(nbthreads,1)")
p.allocatemem(96_000_000, silent=True)
E = p.ellinit([0, -27, 0, 170, 0])
assert p.ellglobalred(E)[0] == 19040
assert [int(p.ellap(E, q)) for q in [2, 5, 7, 17]] == [0, -1, -1, -1]
if sys.argv[1:] == ["--coefficients"]:
    a = p.ellan(E, 420000)
    assert len(a) == 420000 and a[0] == 1
    print("\n".join(str(int(z)) for z in a))
    raise SystemExit(0)
if len(sys.argv) != 1:
    raise SystemExit("Unexpected command line arguments")

# Descending from the quintic field uses only the squareclasses of positive units.
f = p("t^5-t^4-t^2+3*t-1")
assert p.polisirreducible(f) and p.polsturm(f) == 1
assert p.poldisc(f) == p.nfdisc(f) == 119**2
F = p.bnfinit(f)
assert p.bnfcertify(F) == 1 and not len(F.bnf_get_cyc())
for q in [2, 5]:
    assert p.polisirreducible(p.Mod(f, q))
for q in [7, 17]:
    assert sorted((int(Q[2]), int(Q[3])) for Q in p.idealprimedec(F, q)) == [
        (1, 1), (2, 1), (2, 1)]
t = p.Mod(p("t"), f)
r = p.Mod(p("x"), p("x^2+119"))
units = [t**4-t**3-t+2, t**4-t+2]
for u in units:
    assert p.norm(u) == 1
for u, d in zip(units, (t+1, t**4+t**3+1)):
    assert all(int(c) % 4 == 0 for c in p.nfalgtobasis(F, u**31-1-2*d))
print("Quintic field, local degrees, class number and positive unit bits checked")


def next_t(z, s):
    return ((z**4-z**3-2*z+3)/2 +
            s*(-11*z**4+3*z**3-6*z**2+22*z-21)/238)


def point(z, s):
    return [(-2209*z**4+1633*z**3+393*z**2+1618*z-3578)/119,
            s*(-112912*z**4+49064*z**3+60813*z**2+99082*z-284358)/14161]


roots = [t]
for _ in range(5):
    roots.append(next_t(roots[-1], r))
assert roots[1] != t and roots[-1] == t and roots[-2] == next_t(t, -r)
assert all(p.subst(f, "t", z) == 0 for z in roots)
points = [point(z, r) for z in roots[:-1]]
assert all(p.ellisoncurve(E, Q) for Q in points)
total = [0]
for Q in points:
    total = p.elladd(E, total, Q)
assert list(total) == [0]
cx = p.elladd(E, points[1], points[-1])[0]
assert cx == (-3313*t**4+1464*t**3+480*t**2+4001*t-6969)/119
z = points[0][0]-9
poly = p.minpoly((z**4+146*z*z-576*z+5329)/(4*z**3-292*z+288))
assert p.poldegree(poly) == 5
assert sum(abs(int(c)) for c in p.Vec(poly)) == 534289619007073345649
e_lower = Fraction(2718, 1000)
assert 534289619007073345649 < e_lower**49 and 6052 < e_lower**9
assert 2**100 > Fraction(2719, 1000)**69 and Fraction(7, 30)*Fraction(69, 100) > Fraction(4, 25)
assert 5 * (Fraction(16, 5)*4)**2 < 29**2
assert [q for q in map(int, p.primes(10)) if q < 29 and
        (q*q < 29 or q == 5 or q % 5 in (1, 4))] == [2, 3, 5, 11, 19]
print("Dihedral generator, actual trace, companion abscissa and index bound checked")

# Multiples of the first point after multiplication by #E(F_l)/p, except at 2.
cases = [
    (2, 131, 144, 5, 55, [0, 1, 0, 1, 0]),
    (3, 839, 804, 163, 194, [1, 0, 1, 2, 2]),
    (5, 1489, 1540, 430, 334, [1, 3, 2, 1, 3]),
    (11, 1489, 1540, 430, 334, [1, 8, 9, 2, 2]),
    (19, 677, 684, 209, 127, [1, 15, 4, 4, 14]),
]
for prime, l, order, t0, r0, values in cases:
    assert p.isprime(l)
    curve = p.ellinit([0, -27, 0, 170, 0], l)
    assert p.ellcard(curve) == order and order % prime == 0
    z, s = p.Mod(t0, l), p.Mod(r0, l)
    assert s*s == -119
    Q = []
    for _ in range(5):
        assert p.subst(f, "t", z) == 0
        S = point(z, s)
        assert p.ellisoncurve(curve, S)
        Q.append(S)
        z = next_t(z, s)
    assert z == t0
    if prime == 2:
        assert [p.kronecker(int(S[0].lift()), l) for S in Q] == [(-1)**k for k in values]
    else:
        assert order % (prime*prime)
        A = p.ellmul(curve, Q[0], order//prime)
        assert len(A) == 2
        for S, k in zip(Q, values):
            assert p.ellmul(curve, S, order//prime) == p.ellmul(curve, A, k)
        if prime == 5:
            moment = p.ellmul(curve, A, sum(j*k for j, k in enumerate(values)))
            assert list(p.lift(moment)) == [186, 573]
    rows = [[values[j], values[j-1]+values[(j+1) % 5]] for j in range(5)]
    assert p.matrank(p.Mod(p.matrix(5, 2, sum(rows, [])), prime)) == 2
print("All five saturation primes and the order-five derivative mod 1489 checked")

# CM orientation and twisted nonzero point.
assert p.qfbclassno(-119) == 10
h = p.qfbprimeform(-119, 7)
a = p.Qfb(38080, -2499, 41)
assert p.qfbred(h) == p.Qfb(6, 5, 6)
assert p.qfbred(a*h) == p.qfbred(p.Qfb(41*19040, -2499, 2))
A = p.ellinit([0, 0, 0, -1033753, -121331448])
R = [p(12206961)/289, p(42636851676)/4913]
assert p.ellisoncurve(A, R)
assert list(p.ellminimalmodel(p.elltwist(E, -119))[:5]) == list(A[:5])
print("CM orientation, class number and rational twist point checked")

src = Path(__file__).with_suffix(".cc").read_text()
for var, x in (("bx", points[0][0]), ("cx", cx)):
    block = src.split(" "+var+" = {")[1].split("};")[0]
    coeff = [int(s) for s in re.findall(r"-?\d+", block)]
    assert len(coeff) == 5 and sum(c*t**i for i, c in enumerate(coeff)) == 119*x
rounded = [int(src.split(" *"+var+' = "')[1].split('"')[0]) for var in ("ru", "rv")]
scale = 10**136
assert 'std::string(136,' in src
basis = p.matrix(3, 3, [1, 0, 0, 0, 1, 0, *rounded, scale])
change = p.qflll(basis)
assert abs(p.matdet(change)) == 1
adj = p.matadjoint(basis*change)
assert max(sum(abs(int(adj[i, j])) for j in range(3)) for i in range(3))*10**43 < scale
print("The rounded period lattice has no nonzero vector of sup norm at most 10^43")
