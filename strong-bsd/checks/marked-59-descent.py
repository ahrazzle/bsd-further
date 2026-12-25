"""Finite checks for marked-59-descent.md.

Requires cypari2 and the adjacent marked-59-calibration.py.
All squareclass tests are performed with exact rational arithmetic.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
from runpy import run_path

C = run_path(str(Path(__file__).with_name("marked-59-calibration.py")))
pari = C["pari"]
S = C["S"]
BASE = C["BASE"]
BAD = (2, 5, 7, 17)


def ordp(x, p):
    if x == 0:
        return 10000
    n = F(x).numerator
    d = F(x).denominator
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    assert abs(v) < 10000
    return v


def mod(x, m):
    return (F(x).numerator*pow(F(x).denominator, -1, m)) % m


def q_class(x, p):
    assert x
    if p == -1:
        return int(x < 0)
    v = ordp(x, p)
    u = F(x)/F(p)**v
    if p == 2:
        return v % 2, mod(u, 8)
    return v % 2, pow(mod(u, p), (p-1)//2, p)


def q_kummer(x, roots):
    return tuple(x-r if x != r else prod(x-s for s in roots if s != r)
                 for r in roots[:2])


def local_vectors(gens, one, times):
    out = [(one, one)]
    for a, b in gens:
        out += [(times(a, x), times(b, y)) for x, y in out]
    return out


def counts(tag, classes, places, square, vectors, expected):
    keep = list(product(range(len(classes)), repeat=2))
    steps = []
    for p in places:
        lookup = [square(x, p) for x in classes]
        table, size = vectors(p)
        image = {(square(x, p), square(y, p)) for x, y in table}
        assert len(image) == size
        keep = [(i, j) for i, j in keep if (lookup[i], lookup[j]) in image]
        steps.append(len(keep))
    assert steps == expected
    print(tag, steps)


def q_test(d, gens, extras, expected):
    roots = (-9*d, d, 8*d)
    places = [-1, 2, 5, 7, 17]+([3, 37] if d % 111 == 0 else [])
    classes = [prod(x for j, x in enumerate(places) if (i >> j) & 1)
               for i in range(1 << len(places))]

    def vectors(p):
        xs = list(roots[:2])+gens
        if p in extras:
            x = extras[p]
            assert x not in roots
            assert q_class(prod(x-r for r in roots), p) == q_class(1, p)
            xs.append(x)
        v = [q_kummer(x, roots) for x in xs]
        return local_vectors(v, 1, lambda a, b: a*b), (2 if p == -1 else 8 if p == 2 else 4)

    counts(("Q", d), classes, places, q_class, vectors, expected)


# Pairs represent a + b sqrt(10).
def mul(x, y):
    a, b = x
    c, d = y
    return a*c+10*b*d, a*d+b*c


def times(xs):
    z = (1, 0)
    for x in xs:
        z = mul(z, x)
    return z


def f_class(x, p):
    a, b = x
    assert a or b
    if abs(p) == 1:
        if a*b*p >= 0:
            return int(a < 0 or b*p < 0)
        return int((a < 0) == (a*a > 10*b*b))
    if p in (2, 5):
        w = min(2*ordp(a, p), 1+2*ordp(b, p))
        scale = F(10)**(w//2)
        a, b = F(a)/scale, F(b)/scale
        if w % 2:
            a, b = b, a/10
        if p == 5:
            return w % 2, pow(mod(a, p), 2, p)
        A, B = mod(a, 8), mod(b, 4)
        assert A % 2
        return w % 2, min((A, B), ((3*A+20*B) % 8, (2*A+3*B) % 4))
    assert p in (7, 17)
    v = min(ordp(a, p), ordp(b, p))
    scale = F(p)**v
    A, B = mod(F(a)/scale, p), mod(F(b)/scale, p)
    return v % 2, pow((A*A-10*B*B) % p, (p-1)//2, p)


def f_kummer(x, roots):
    a, b = x
    return tuple((a-r, b) if a != r or b else
                 (prod(a-s for s in roots if s != r), 0) for r in roots[:2])


def f_test(roots, generators, extras, expected):
    basis = ((-1, 0), (3, 1), (2, 0), (0, 1), (7, 0), (17, 0))
    classes = [times(g for i, g in enumerate(basis) if (j >> i) & 1)
               for j in range(64)]

    def vectors(p):
        xs = [(r, 0) for r in roots[:2]+generators]
        for a, b in extras.get(p, []):
            z = times((a-r, b) for r in roots)
            assert f_class(z, p) == f_class((1, 0), p)
            xs.append((a, b))
        v = [f_kummer(x, roots) for x in xs]
        return local_vectors(v, (1, 0), mul), (2 if abs(p) == 1 else 16 if p == 2 else 4)

    counts(("F", roots), classes, (1, -1, 2, 5, 7, 17), f_class, vectors, expected)


def two_descent():
    q_test(1, [-8, -1], {}, [512, 64, 32, 16, 16])
    q_test(10, [], {2: -2, 17: 1}, [512, 64, 16, 8, 4])
    q_test(-7, [65], {17: 1}, [512, 64, 32, 16, 8])
    q_test(-70, [F(-20795, 81)], {}, [512, 64, 16, 8, 8])
    q_test(-1110, [F(-9932070, 2809)], {2: -3}, [8192, 1024, 256, 64, 16, 8, 8])
    q_test(777, [], {2: 4, 5: -5, 17: -1}, [8192, 1024, 256, 64, 16, 4, 4])
    q_test(7770, [], {2: -3}, [8192, 1024, 256, 64, 16, 4, 4])
    f_test([0, 10, 17], [1, 8], {2: [(-1, 0), (-2, -1)], 7: [(0, -1)], 17: [(-2, -1)]},
           [2048, 1024, 128, 64, 32, 16])
    f_test([-56, -7, 63], [65, F(-20795, 810)],
           {2: [(1, -1)], 5: [(-2, -2)], 17: [(-1, -1)]},
           [2048, 1024, 64, 32, 32, 16])


def aux_curve(d, conductor, tamagawa):
    A, B = -73*d*d, 72*d**3
    X = pari.ellinit([0, 0, 0, A, B])
    red = X.ellglobalred()
    assert int(red[0]) == conductor and int(red[2]) == tamagawa
    assert list(red[1]) == [1, 0, 0, 0]
    sizes = [int(X.ellcard(q)) for q in (11, 31)]
    assert gcd(*sizes) == 4 and sizes[0] % 31 and sizes[1] % 11
    print("local data", d, conductor, tamagawa, sizes)
    return X


def gcd_bound(d):
    A, B = -73*d*d, 72*d**3
    assert A < 0 and (8*B)**2 < 4*(-2*A)*(A*A-1)
    factors = []
    for p in (2, 3, 5, 7, 17, 37):
        roots, power = [0], 1
        while roots:
            nxt = p*power
            roots = [x+power*i for x in roots for i in range(p)
                     if all(u % nxt == 0 for u in C["dup"](x+power*i, 1, A, B))]
            power = nxt
        factors.append(power//p)
    assert max(1+2*abs(A)+8*abs(B)+A*A, 4*(1+abs(A)+abs(B)), prod(factors)) < 2**62
    return factors


def check_indivisible(d, x):
    roots = (-9*d, d, 8*d)
    a = q_kummer(x, roots)
    for t in [(1, 1)]+[q_kummer(r, roots) for r in roots]:
        assert any(q_class(u*v, p) != q_class(1, p) for u, v in zip(a, t)
                   for p in (-1, 2, 3, 5, 7, 17, 37))


def derivative(disc, conductor):
    x = isqrt(4*C["PI"]**2//conductor)
    assert S//8000 < x < S//2000
    count = 16*S//x
    char = [int(pari.kronecker(disc, n)) for n in range(abs(disc))]
    der = 0
    for n, a in enumerate(BASE.ellan(count), 1):
        an = int(a)*char[n % len(char)]
        if an:
            t = n*x
            val = C["log_ratio"](16*S, t)+C["E1_16"]-C["e1_part"](t)
            der += 2*an*val//n
    print("folded derivative", disc, "terms", count, "milli", 1000*der//S)
    return der


def new_twists():
    aux_curve(777, 111**2*133280, 512)
    aux_curve(7770, 111**2*1332800, 2048)
    d = -1110
    conductor = 111**2*190400
    curve = aux_curve(d, conductor, 1024)
    pt = [pari(-9932070)/2809, pari(62341624800)/148877]
    assert curve.ellisoncurve(pt)
    check_indivisible(d, F(-9932070, 2809))
    factors = gcd_bound(d)
    assert factors == [64, 81, 5**6, 49, 17**2, 37**4]
    assert prod(factors) < 1300000**3
    found = list(curve.ellratpoints(5000000))
    assert len(found) == 3 and all(p[1] == 0 for p in found)
    h = C["point_height"](pt, -73*d*d, 72*d**3)
    assert 11020*S < 1000*h < 11050*S
    print("height milli", 1000*h//S, "gcd factors", factors)
    der = derivative(-4440, conductor)
    assert 36700*S < 1000*der < 36740*S
    w = C["period"](17, 10)*S//isqrt(1110*S*S)
    assert 999*128*w*h < 1000*der*S < 1001*128*w*h


def odd_inputs():
    assert int(pari.qfbclassno(-111)) == 8
    for q, a, excluded in [(3, 0, [5, 11, 17]), (11, -4, [3, 13, 19]),
                            (19, 4, [7, 37, 43, 67, 163])]:
        assert a == int(BASE.ellap(q))
        assert all(pari.kronecker(a*a-4*q, p) == -1 for p in excluded)


if __name__ == "__main__":
    two_descent()
    new_twists()
    odd_inputs()
