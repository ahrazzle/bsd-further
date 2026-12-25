"""Field tables for marked-59-four.md. Needs cypari2 for the independent Tate reduction checks."""
from fractions import Fraction as F
from math import prod, isqrt


def square(x):
    u = F(x)
    return (u >= 0 and isqrt(u.numerator)**2 == u.numerator
            and isqrt(u.denominator)**2 == u.denominator)


def support_square(x):
    return any(square(x*t) for t in (1, 10, 777, 7770))


def kum(x, roots):
    if x is None:
        return (1, 1)
    return tuple(x-r if x != r else prod(r-s for s in roots if s != r) for r in roots[:2])


def span(values, identity=1, op=lambda a, b: a*b):
    v = [(identity, identity)]
    for a, b in values:
        v += [(op(u, a), op(w, b)) for u, w in v]
    return v


B = (-56, -7, 63)
C = (-560, -70, 630)
XB = (65, F(1639*7, 111), F(-9932070*7, 2809*1110))
XC = (F(-20795, 81), F(-9932070*7, 2809*111), F(1639*70, 111))


def full_lattice():
    x = [XB[0], XC[0]/10, XB[1], XB[2]]
    zs = span([kum(u, B) for u in x])
    trivial = []
    for i, (a, b) in enumerate(zs):
        for t in (None,)+B:
            u, v = kum(t, B)
            if support_square(a*u) and support_square(b*v):
                trivial.append((i, t))
    assert trivial == [(0, None)]
    print("field lattice 64 tests", trivial)


def ordp(x, p):
    if x == 0:
        return 10000
    n, d = F(x).numerator, F(x).denominator
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    assert abs(v) < 10000
    return v


def mod(x, a):
    return F(x).numerator*pow(F(x).denominator, -1, a) % a


def rational(x, p):
    assert x
    v = ordp(x, p)
    z = F(x)/F(p)**v
    return (v % 2, mod(z, 8) if p == 2 else pow(mod(z, p), (p-1)//2, p))


def mult(x, y, D):
    a, b = x
    c, d = y
    return a*c+D*b*d, a*d+b*c


def local(x, D, p):
    a, b = x
    assert a or b
    if rational(D, p) == rational(1, p):
        assert not b
        return rational(a, p)
    assert p in (5, 7, 17)
    if D % p == 0:
        v = min(2*ordp(a, p), 1+2*ordp(b, p))
        t = F(D)**(v//2)
        a, b = F(a)/t, F(b)/t
        if v % 2:
            a, b = b, a/D
        return v % 2, pow(mod(a, p), (p-1)//2, p)
    v = min(ordp(a, p), ordp(b, p))
    t = F(p)**v
    a, b = mod(F(a)/t, p), mod(F(b)/t, p)
    return v % 2, pow((a*a-D*b*b) % p, (p-1)//2, p)


def test(D, roots, extras, expected):
    own, other = (XB, XC) if roots == B else (XC, XB)
    opposite = C if roots == B else B
    index = 1 if D == 777 else 2
    xs = list(opposite[:2])+[other[0], other[index]]
    vectors = span([kum(x, opposite) for x in xs])
    original = [kum(x, roots) for x in list(roots[:2])+[own[0]]]
    keep = list(range(16))
    steps = []
    places = (2, 5, 7) if D == 777 else (5, 7, 17)
    for p in places:
        vs = [((x, 0), (y, 0)) for x, y in original]
        if p in extras:
            a, b = extras[p]
            xyz = [(a-r, b) for r in roots]
            z = mult(mult(xyz[0], xyz[1], D), xyz[2], D)
            assert local(z, D, p) == local((1, 0), D, p)
            vs.append(xyz[:2])
        vals = span(vs, (1, 0), lambda x, y: mult(x, y, D))
        image = {(local(x, D, p), local(y, D, p)) for x, y in vals}
        assert len(image) == (8 if p == 2 else 4)
        keep = [i for i in keep if tuple(local((a, 0), D, p) for a in vectors[i]) in image]
        steps.append(keep)
    assert steps == expected
    print("D", D, "source", "B" if roots == B else "C", "kernels", steps)


def kernels():
    test(777, B, {5: (0, -1), 7: (0, -7)},
         [[0, 1, 10, 11], [0, 1], [0, 1]])
    test(777, C, {7: (-21, -21)},
         [[0, 3, 8, 11], [0, 3, 8, 11], [0, 3]])
    test(7770, B, {5: (-2, -2), 7: (-7, -7), 17: (1, 0)},
         [[0, 1, 6, 7, 10, 11, 12, 13], [0, 7, 10, 13], [0, 7, 10, 13]])
    test(7770, C, {7: (0, -7)},
         [list(range(16)), list(range(16)), [0, 2, 4, 6, 9, 11, 13, 15]])


def local_reduction(disc, base, cp, correction):
    """Independently check the displayed local factors over each number field."""
    from cypari2 import Pari
    pari = Pari()
    pari.allocatemem(64 << 20, 512 << 20, silent=True)
    pari("default(nbthreads,1)")
    equations = {
        40: "y^2-10",
        777: "y^2-777",
        31080: "y^2-7770",
        31080**2: "y^4-1574*y^2+767^2",
    }
    K = pari.nfinit(pari(equations[disc]))
    assert int(K[2]) == disc
    A = pari.ellinit([-73*base**2, -72*base**3], K)
    scale = 1
    for p, target in zip((2, 5, 7, 17, 3, 37), cp, strict=True):
        count = 1
        for place in K.idealprimedec(p):
            _, _, change, components = A.elllocalred(place)
            count *= int(components)
            scale *= p**(int(place[3])*int(K.idealval(change[0], place)))
        assert count == target, (p, count, target)
    assert scale == correction

def factors():
    for d, split in [(10, False), (777, False), (7770, True)]:
        assert (rational(d, 17) == rational(1, 17)) == split
    assert rational(10, 3) == rational(10, 37) == (0, 1)
    assert rational(777, 2) == (0, 1) and rational(777, 5) == (0, 4)
    for D, scale, p, split in [(777, -7, 7, False), (777, -70, 7, True),
                               (7770, -7, 7, True), (7770, -70, 7, False),
                               (7770, -70, 5, False)]:
        assert (rational(F(scale, D), p) != rational(1, p)) == split
    # (root discriminant squared, source, constituents, finite differential
    #  correction, local component products in order 2,5,7,17,3,37, order)
    data = [
        (40, 7, [7, 70], 1, [4, 4, 4, 2, 1, 1], 1),
        (40, 111, [111, 1110], 1, [4, 2, 2, 2, 16, 16], 1),
        (777, 7, [7, 111], 7, [4, 2, 2, 2, 1, 1], 4),
        (777, 70, [70, 1110], 7, [16, 4, 4, 2, 1, 1], 4),
        (31080, 7, [7, 1110], 7, [4, 4, 4, 4, 1, 1], 4),
        (31080, 70, [70, 111], 70, [4, 2, 2, 4, 1, 1], 16),
        (31080**2, 7, [7, 70, 111, 1110], 49, [16, 4, 4, 4, 1, 1], 4),
    ]
    quotients = {7: 2, 70: 8, 111: 16, 1110: 64}
    for disc, base, ds, correction, cp, answer in data:
        local_reduction(disc, base, cp, correction)
        r = len(ds)
        square_ratio = F(disc*base**r, prod(ds)*correction**2)
        assert square_ratio.denominator == 1 and isqrt(square_ratio.numerator)**2 == square_ratio
        rho = isqrt(square_ratio.numerator)
        quotient = F(16*rho*prod(quotients[d] for d in ds), r**r*prod(cp))
        assert quotient == answer
        print("disc", disc, "base", -base, "period ratio", rho, "components", prod(cp), "order", answer)


if __name__ == "__main__":
    full_lattice()
    kernels()
    factors()
