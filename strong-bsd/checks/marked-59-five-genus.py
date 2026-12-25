"""Genus-character certificate over the quintic field of discriminant 119^2.

Requires cypari2. Use --stream to generate input for marked-59-five-genus.cc.
"""
from collections import defaultdict
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
import sys

from cypari2 import Pari


if not __debug__:
    raise SystemExit("Run with assertions enabled.")
p = Pari()
p("default(nbthreads,1)")
p.allocatemem(96_000_000, silent=True)
f = p("t^5-t^4-t^2+3*t-1")
t = p.Mod(p("t"), f)
r = p.Mod(p("x"), p("x^2+119"))
a0, b0 = -73*111**2, -72*111**3
X = p.ellinit([0, 0, 0, a0, b0])
R = [1639, 53200]
D = -119*111**2
N = 19040
den = [-22543435862620147, 12638443548513774, 6116289305599153,
       5014003276174036, -12250091312453363]
xn = [57598774943030508800606265468404319, -194474424749969020819240699042935429,
      -122981723389240130812427022810075486, -71583013409478321797442645550123341,
      130533105533180172641111302599536043]
yn = [-4292813476942731405881488935724627038054768664495320,
      97205615350938017432230019038635291241838327421046920,
      -59770905772722229030275591770450746289626156841640120,
      -27532903633433040835974315894363457788124638276316110,
      -76557171150658262471331492585322466424963624335192580]


def next_t(z, s):
    return ((z**4-z**3-2*z+3)/2 +
            s*(-11*z**4+3*z**3-6*z**2+22*z-21)/238)


def poly(coeffs, z):
    return sum(a*z**i for i, a in enumerate(coeffs))


def point(z):
    d = poly(den, z)
    return [poly(xn, z)/d**2, poly(yn, z)/d**3]


def rational_part(v):
    assert p.poldegree(v.lift(), "x") <= 0
    return v.lift().polcoef(0, "x")


def relative_descent():
    F = p.bnfinit(f)
    assert p.bnfcertify(F) == 1 and not len(F.bnf_get_cyc())
    assert p.polisirreducible(p.Mod(f, 3))
    a = 2*t**4-t**3+t+4
    b = 3*t**4-2*t**2-5*t+6
    units = [t**4-t**3-t+2, t**4-t+2]
    assert [p.norm(u) for u in units+[a, b]] == [1, 1, 37**2, 37**2]
    primes = list(p.idealprimedec(F, 37))
    assert sorted(int(q[3]) for q in primes) == [1, 2, 2]
    rows = []
    for q in primes:
        if q[3] == 1:
            continue
        cols = []
        for u in units+[a, b]:
            v = int(p.idealval(F, u, q))
            x = p.nfmodpr(F, u/37**v, q)
            assert x**684 in [1, -1, 36]
            cols.append((v, int(x**684 != 1)))
        rows.append(cols)
    assert sorted(rows) == [
        [(0, 0), (0, 1), (1, 0), (0, 0)],
        [(0, 1), (0, 0), (0, 0), (1, 0)]]
    for u, d in zip([a, b], [t**4+t**2+t+1, t**4+t]):
        assert all(int(c) % 4 == 0 for c in p.nfalgtobasis(F, u**31-1-2*d))
    print("Relative Selmer local data above 3, 37 and 2 checked")


def orbit():
    z = t
    pts = []
    for _ in range(5):
        assert p.subst(f, "t", z) == 0
        Q = point(z)
        assert p.ellisoncurve(X, Q)
        pts.append(Q)
        z = next_t(z, r)
    assert z == t
    T = [0]
    for Q in pts:
        T = X.elladd(T, Q)
    assert T == X.ellsub([-888, 0], R)
    C = X.elladd(pts[1], pts[4])
    Z = X.ellsub(pts[1], pts[4])
    assert len(Z) == 2 and Z[1] != 0
    return pts[0], [rational_part(x) for x in C], rational_part(Z[0])


def bounds(Q, C, z):
    low = Fraction(2718, 1000)
    high = Fraction(2719, 1000)
    assert Fraction(14, 15)*Fraction(69, 100)+Fraction(470, 100) > Fraction(532, 100)
    assert 2**100 > high**69 and 111**100 > high**470
    assert max(1+2*abs(a0)+8*abs(b0)+a0*a0, 4*(1+abs(a0)+abs(b0))) < low**30
    for v, limit in [(Q[0], 82), (C[0], 122), (z, 183)]:
        h = p.minpoly(v)
        assert p.poldegree(h) == 5
        assert sum(abs(int(n)) for n in p.Vec(h)) < low**(5*limit)
    assert 5*193**2 < (2*210)**2*(Fraction(314, 100)*Fraction(133, 100)/4)**2
    print("Trace, companion coordinates, lower and upper height bounds checked")


# Each rational prime in the second slot splits completely in L.
cases = [
    (2, 131), (3, 443), (19, 443), (7, 701), (13, 701), (5, 853),
    (29, 1433), (89, 1459), (191, 1471), (11, 1489), (41, 2671),
    (139, 2791), (149, 2953), (79, 3571), (31, 3719), (101, 4909),
    (199, 5683), (179, 8467), (59, 9887), (71, 11909), (151, 13931),
    (109, 15971), (61, 21559), (131, 25409), (181, 50123),
]


def saturation():
    needed = [ell for ell in map(int, p.primes([2, 209]))
              if ell**2 < 210 or ell == 5 or ell % 5 in (1, 4)]
    assert sorted(ell for ell, _ in cases) == needed
    for ell, q in cases:
        assert p.isprime(q)
        roots = p.polrootsmod(f, q)
        assert len(roots) == 5
        z, s = roots[0], p.sqrt(p.Mod(-119, q))
        E = p.ellinit([0, 0, 0, a0, b0], q)
        pts = []
        for _ in range(5):
            assert p.subst(f, "t", z) == 0
            B = point(z)
            assert E.ellisoncurve(B)
            pts.append(B)
            z = next_t(z, s)
        assert z == roots[0]
        points = [E.ellsub(pts[(i+1) % 5], pts[i-1]) for i in range(5)]
        if ell == 2:
            bits = [int(p.kronecker(int(u[0].lift())-999, q)) for u in points]
            assert 0 not in bits
            vector = [(1-a)//2 for a in bits]
        else:
            n = int(E.ellcard())
            assert n % ell == 0 and n % (ell*ell)
            reduced = [E.ellmul(u, n//ell) for u in points]
            assert len(reduced[0]) == 2
            lookup = {str(E.ellmul(reduced[0], k)): k for k in range(ell)}
            vector = [lookup[str(u)] for u in reduced]
        rows = [[vector[j], vector[j-1]+vector[(j+1) % 5]] for j in range(5)]
        assert p.matrank(p.Mod(p.matrix(5, 2, sum(rows, [])), ell)) == 2
    print("Saturation at all", len(needed), "candidate primes checked")


def formkey(u):
    return tuple(map(int, p.Vec(p.qfbred(u))))


def project(fm, table):
    a, b, c = formkey(fm)
    for k in [0, 1, -1, 2, 3, -2, 5, 11]:
        A, B = a+k*b+k*k*c, b+2*k*c
        if gcd(A, 111) != 1:
            continue
        chi = int(p.kronecker(-111, A))
        B = B*pow(111, -1, 2*A) % (2*A)
        assert (B*B+119) % (4*A) == 0
        j = table[formkey(p.Qfb(A, B, (B*B+119)//(4*A)))]
        return j % 5, chi
    raise ValueError("prime-to-conductor representative missing")


def labels():
    g = p.Qfb(5, 1, 6)
    table = {formkey(g**j): j for j in range(10)}
    assert len(table) == p.qfbclassno(-119) == 10
    g7, g17 = (p.qfbprimeform(D, q) for q in (7, 17))
    subgroup = [g7**0, g7, g17, g7*g17]
    assert len({formkey(x) for x in subgroup}) == 4
    assert all(formkey(x**2) == formkey(g7**0) for x in subgroup)
    assert all(project(x, table) == (0, 1) for x in subgroup)
    ref = -12019
    assert project(p.Qfb(N, ref, (ref**2-D)//(4*N)), table) == (1, 1)
    covered = set()
    raw = []
    for a in range(1, 401):
        for first in (-12019, 10829, -10829, 12019):
            m = (5 if (first-ref) % 5 else 1)*(32 if (first-ref) % 64 else 1)
            e = 1 if m < 32 else -1
            assert (first*first-D) % (4*N) == 0
            assert (first+ref) % (2*m) == 0 and (first-ref) % (2*N//m) == 0
            for k in range(-(a//2), a-a//2):
                b = first+2*N*k
                if (b*b-D) % (4*N*a):
                    continue
                c = (b*b-D)//(4*N*a)
                if gcd(gcd(a*N, b), c) != 1:
                    continue
                fm = p.Qfb(a*N//m, b, c*m)
                key = formkey(fm)
                if key in covered:
                    continue
                j, chi = project(fm, table)
                if j != 3:
                    continue
                orb = {formkey(fm*u) for u in subgroup}
                assert len(orb) == 4 and not covered.intersection(orb)
                covered.update(orb)
                raw.append((a, b, e*chi))
    assert len(covered) == 152 and len(raw) == 38
    merged = defaultdict(int)
    for a, b, s in raw:
        merged[a, abs(b)] += s*(1 if b > 0 else -1)
    result = [(a, b, s) for (a, b), s in sorted(merged.items()) if s]
    assert len(result) == 21 and sum(abs(z[2]) for z in result) == 38
    return result


def rational_coeffs(v):
    aa = list(p.Vecrev(v.lift()))
    aa += [p(0)]*(5-len(aa))
    d = lcm(*(int(p.denominator(a)) for a in aa))
    return [int(d*x) for x in aa]+[d]


def separation():
    source = Path(__file__).with_suffix(".cc").read_text()
    rounded = [int(source.split(" *"+tag+' = "')[1].split('"')[0]) for tag in ("ru", "rv", "rw")]
    scale = 10**180
    mat = p.matrix(4, 4, [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]+rounded+[scale])
    change = p.qflll(mat)
    assert abs(p.matdet(change)) == 1
    adj = p.matadjoint(mat*change)
    assert max(sum(abs(int(adj[i, j])) for j in range(4)) for i in range(4))*10**44 < scale
    print("No nonzero rounded lattice vector of sup norm at most 10^44")


def stream(Q, C, rows):
    for B in [X.ellmul(Q, 2), C]:
        for u in B:
            print(*rational_coeffs(u))
    n = 2220*max(a for a, _, _ in rows)
    print(n)
    E = p.ellinit([0, -27, 0, 170, 0])
    print("\n".join(str(int(a)) for a in E.ellan(n)))
    for row in rows:
        print(*row)


Q, C, z = orbit()
rows = labels()
if sys.argv[1:] == ["--stream"]:
    stream(Q, C, rows)
elif len(sys.argv) == 1:
    relative_descent()
    bounds(Q, C, z)
    saturation()
    print("152 CM classes in 38 orbits collected into", len(rows), "Fourier evaluations")
    separation()
else:
    raise SystemExit("Unexpected command line arguments")
