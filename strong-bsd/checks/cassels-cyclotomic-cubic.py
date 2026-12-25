"""Exact local two-descent for the four twists over Q(t), t^3-3t+1=0."""
from itertools import product
from functools import cache


def add(x, a):
    return x[0]+a, x[1], x[2]


def mul(x, y):
    a, b, c = x
    d, e, f = y
    z = b*f+c*e
    return a*d-z, a*e+b*d+3*z-c*f, a*f+b*e+c*d+3*c*f


def norm(x):
    a, b, c = x
    return a**3+6*c*a*a+(-3*b*b+3*c*b+9*c*c)*a-b**3+3*c*c*b+c**3


def mod8(x):
    return tuple(v % 8 for v in x)


def unit_map():
    units = [a for a in product(range(8), repeat=3) if any(i % 2 for i in a)]
    bits = {mod8(mul(x, x)): 0 for x in units}
    assert len(bits) == 28
    k = 1
    for x in units:
        if x not in bits:
            bits.update({mod8(mul(x, y)): k | j for y, j in bits.items()})
            k *= 2
    assert k == 16 and len(bits) == len(units)
    return bits


UNITS = unit_map()
T = (0, 1, 0)
T2 = (-2, 0, 1)
T3 = (2, -1, -1)
SMALL = [(-1, 0, 0), T, T2, (2, 0, 0), (2, -1, 0), (5, 0, 0),
     (7, 0, 0), add(T, 3), add(T2, 3), add(T3, 3)]
assert [norm(x) for x in SMALL] == [-1, -1, -1, 8, 3, 125, 343, 17, 17, 17]
D = 15121
EXTRA = [(20, 11, 4), (14, -4, 7), (50, -7, -11)]
assert mul(mul(*EXTRA[:2]), EXTRA[2]) == (D, 0, 0)
assert all(norm(x) == D for x in EXTRA)


@cache
def roots(p):
    if p not in (17, D):
        return [0]
    ans = []
    for x in range(p):
        if (x**3-3*x+1) % p:
            continue
        for e in range(2, 5):
            x = (x-(x**3-3*x+1)*pow(3*x*x-3, -1, p**e)) % p**e
        assert (x**3-3*x+1) % p**4 == 0
        ans.append(x)
    assert len(ans) == 3
    return ans


@cache
def local(x, p, root):
    assert any(x)
    if p == 2:
        v = 0
        while not any(a % 2 for a in x):
            v ^= 16
            x = tuple(a//2 for a in x)
        return v | UNITS[mod8(x)]
    if p in (17, D):
        u = sum(x[j]*root**j for j in range(3)) % p**4
        assert u
    else:
        u = norm(x)
    v = 0
    while u % p == 0:
        u //= p
        v ^= 2
    return v | int(pow(u, (p-1)//2, p) != 1)


def basis(items):
    ans = {}
    for u in items:
        while u:
            j = u.bit_length()-1
            if j not in ans:
                ans[j] = u
                break
            u ^= ans[j]
    return ans


def conditions(p, root, d, S):
    a, b = 10*d, 17*d
    width = 5 if p == 2 else 2
    def image(x):
        return local(x, p, root)
    def pair(x, y):
        return image(x) | (image(y) << width)
    images = [pair((a*b, 0, 0), (-a, 0, 0)),
              pair((a, 0, 0), (a*(a-b), 0, 0))]
    xs = []
    for x in product(range(-3, 5), repeat=3):
        if len(basis(images)) == width:
            break
        if not any(x):
            continue
        if image(x) ^ image(add(x, -a)) ^ image(add(x, -b)):
            continue
        u = pair(x, add(x, -a))
        if len(basis(images+[u])) > len(basis(images)):
            xs.append(x)
            images.append(u)
    space = basis(images)
    assert len(space) == width
    print("place", p, root % p, "supplementary abscissae", xs)
    equations = [0]*(2*width)
    for i, x in enumerate(S):
        for j in range(2):
            u = image(x) << (j*width)
            for k in sorted(space, reverse=True):
                if (u >> k) & 1:
                    u ^= space[k]
            for k in range(2*width):
                equations[k] |= ((u >> k) & 1) << (i+j*len(S))
    return equations


def check(d):
    print("twist", d)
    S = SMALL + (EXTRA if d % D == 0 else [])
    # At real places C has matching signs, and E has positive first coordinate.
    equations = [m | (m << len(S)) if d < 0 else m for m in (3, 5, 1)]
    for p in [2, 3, 5, 7, 17] + ([D] if d % D == 0 else []):
        for root in roots(p):
            equations.extend(conditions(p, root, d, S))
    assert len(basis(equations)) == (16 if d % D else 20)
    print("unknowns", 2*len(S), "rank", len(basis(equations)),
          "Selmer dimension", 2*len(S)-len(basis(equations)))


if __name__ == "__main__":
    check(-3)
    check(1)
    check(D)
    check(-3*D)
