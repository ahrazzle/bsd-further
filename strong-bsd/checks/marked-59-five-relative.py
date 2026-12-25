"""Certificate for the relative calculation and the auxiliary rank-zero pairing.

Requires cypari2 and the adjacent marked-59-descent.py, marked-59-calibration.py.
"""
from fractions import Fraction as F
from math import isqrt, prod
from pathlib import Path
from runpy import run_path


if not __debug__:
    raise SystemExit("Run with assertions enabled.")
M = run_path(str(Path(__file__).with_name("marked-59-descent.py")))
C = M["C"]
p, E, S = M["pari"], M["BASE"], M["S"]
p("default(nbthreads,1)")
p.allocatemem(96_000_000, silent=True)


def curve(d, conductor, components, types, sign):
    A = p.ellinit([0, 0, 0, -73*d*d, 72*d**3])
    red = A.ellglobalred()
    assert int(red[0]) == conductor and list(red[1]) == [1, 0, 0, 0]
    assert list(p.ellminimalmodel(p.elltwist(E, d))[:5]) == list(A[:5])
    assert int(A.ellrootno()) == sign
    bad = [2, 5, 7, 17]+([3, 37] if d == 13209 else [])
    assert [int(A.elllocalred(q)[3]) for q in bad] == components
    assert [int(A.elllocalred(q)[1]) for q in bad] == types
    for q in bad:
        assert A.ellap(q) == E.ellap(q)*p.kronecker(d, q)
    assert int(red[2]) == prod(components)
    print("Curve", d, "conductor", conductor, "components", components, "sign", sign)
    return A


A = curve(-119, 2265760, [2, 2, 4, 4], [3, 6, -6, -6], -1)
B = curve(13209, 27916428960, [2, 2, 4, 4, 4, 4], [3, 6, -6, -6, -1, -1], 1)
assert [p.kronecker(-111, q) for q in [2, 5, 7, 17]] == [1]*4
R = [p(12206961)/289, p(42636851676)/4913]
assert A.ellisoncurve(R)
A13 = p.ellinit([0, 0, 0, -1033753, -121331448], 13)
assert A13.ellcard() == 12
assert list(p.lift(A13.ellmul([p.Mod(z, 13) for z in R], 4))) == [1, 11]
M["q_test"](-119, [F(12206961, 289)], {}, [512, 64, 32, 8, 8])
M["q_test"](13209, [], {2: 4}, [8192, 1024, 256, 64, 32, 16, 16])


def paired_classes():
    v = M["ordp"]
    roots = [-9*13209, 13209, 8*13209]
    D = [21, -21, -1]
    Dp = [2, -222, -111]
    assert all(C["square"](prod(row)) for row in (D, Dp))
    # Check all three conic base points used for the tangent equations.
    assert 378**2-21*49**2 == 7*13209
    assert 462**2+21*23**2 == 17*13209
    assert 79**2+7**2 == 10*13209//21
    # The first-coordinate bits of the root points and the two new classes.
    first = [M["q_kummer"](x, roots)[0] for x in roots[:2]]+[21, 2]
    assert all(not C["square"](prod(a for j, a in enumerate(first) if (k >> j) & 1))
               for k in range(1, 16))
    for q in [-1, 2, 3, 5, 7, 17, 37]:
        xs = roots[:2]+([4] if q == 2 else [])
        gens = [M["q_kummer"](x, roots) for x in xs]
        vec = M["local_vectors"](gens, 1, lambda x, y: x*y)
        image = {(M["q_class"](a, q), M["q_class"](b, q)) for a, b in vec}
        for a, b, _ in (D, Dp):
            assert (M["q_class"](a, q), M["q_class"](b, q)) in image
    cases = [
        (2, 4, 4, (9, 15, 2), (1, -1, 1)),
        (3, 12, 2, (4, 8, 3), (1, 1, 1)),
        (5, 3, 1, (2, 1, 2), (1, 1, 1)),
        (7, 175, 2, (19, 7, 14), (1, 1, 1)),
        (17, 1, 2, (43, 172, 242), (1, 1, 1)),
        (37, 1, 2, (57, 435, 660), (-1, -1, 1)),
    ]
    parity = 1
    for q, x, n, z, symbols in cases:
        for root, d, t in zip(roots, D, z):
            a = F(x-root, d)
            assert n > v(2*t, q)
            assert v(t*t-a, q) >= n+v(2*t, q)
        u1, u2, u3 = z
        tangent = [-49*u2+18*u3-4403, 23*u1+22*u3-10693, 7*u1+79*u2-6290]
        assert max(v(a, q) for a in tangent)+(3 if q == 2 else 1) <= n
        assert tuple(int(p.hilbert(a, d, q)) for a, d in zip(tangent, Dp)) == symbols
        parity *= prod(symbols)
    assert parity == -1
    print("Auxiliary two-Selmer basis and tangent pairing minus one")


def height():
    a, b = -1033753, -121331448
    assert (8*b)**2 < -8*a*(a*a-1)
    assert max(1+2*abs(a)+8*abs(b)+a*a, 4*(1+abs(a)+abs(b))) < F(2718, 1000)**28
    assert 55**3 + abs(a)*55+b < 0
    h = C["point_height"](R, a, b)
    assert 15982*S < 1000*h < 15983*S
    assert F(15983, 1000)+F(28, 3*4**5) < F(15993, 1000)
    print("32-fold height in thousandths", 1000*h//S)


def folded_values():
    pi = C["PI"]
    lam = isqrt(4*pi*pi//2265760)
    assert S//250 < lam < S//230
    terms = 16*S//lam
    assert terms < 4000
    derivative = 0
    for n, a in enumerate(E.ellan(terms), 1):
        an = int(a)*int(p.kronecker(-119, n))
        if an:
            t = n*lam
            value = C["log_ratio"](16*S, t)+C["E1_16"]-C["e1_part"](t)
            derivative += 2*an*value//n
    assert 101528*S < 10000*derivative < 101536*S
    period = 2*C["period"](17, 10)*S//isqrt(119*S*S)
    assert 15881*S < 100000*period < 15882*S
    assert F(399, 100) < F(10152, 1000)/(F(15883, 100000)*F(15993, 1000))
    assert F(401, 100) > F(10154, 1000)/(F(15880, 100000)*F(15982, 1000))
    print("A derivative", terms, "terms, ten-thousandths", 10000*derivative//S)

    beta = isqrt(4*pi*pi//27916428960)
    assert S//27000 < beta < S//26000
    terms = 21*S//beta
    assert terms < 570000
    z = C["exp_minus"](beta)
    chi = [int(p.kronecker(13209, n)) for n in range(13209)]
    power, total = S, 0
    for n, a in enumerate(E.ellan(terms), 1):
        power = power*z//S
        total += 2*int(a)*chi[n % 13209]*power//n
    omega = 2*C["period"](17, 7)*S//isqrt(13209*S*S)
    assert 16*S < 1000*omega < 17*S
    assert 100*abs(total-256*omega) < omega
    print("B central coefficient", terms, "terms, within 0.01 of 256 after scaling")


paired_classes()
height()
folded_values()
