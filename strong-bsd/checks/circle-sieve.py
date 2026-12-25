"""Small exact checks of the projective sieve on the curve of conductor 389."""
from fractions import Fraction as F
from functools import cache
from math import gcd, isqrt


def delta(a, b):
    return b*(4*a**3+4*a*a*b-8*a*b*b+b**3)


def factor(q):
    out = {}
    p = 2
    while p*p <= q:
        while q % p == 0:
            out[p] = out.get(p, 0)+1
            q //= p
        p += 1
    if q > 1:
        out[q] = 1
    return out


def symbol(x, p):
    if x % p == 0:
        return 0
    return 1 if pow(x, p//2, p) == 1 else -1


@cache
def prime_data(p):
    bits = [symbol(delta(a, 1), p) for a in range(p)] + [0]
    ap = -sum(bits)
    mass = F(bits.count(-1), p+1)
    return ap, mass


def direct_nonsplit(p, k):
    """Ramanujan sum after the unimodular binary change of variables."""
    q = p**k
    total = 0
    for x in range(q):
        if symbol(delta(x, 1), p) != -1:
            continue
        for y in range(q):
            for z in range(q):
                h = y*y+y*z-(x**3+x*x-2*x)*z*z
                total += q*int(h % q == 0) - (q//p)*int(h % (q//p) == 0)
    return F(total, q**3)


def local_checks():
    for p, depth in ((3, 3), (5, 3), (7, 2), (11, 2)):
        ap, mass = prime_data(p)
        g = (F(1), F(-ap*(p-1), p*p), F(-1, p*p))
        h = (mass, -mass*(1-F(1, p*p)), -mass*F(1, p*p))
        for k in range(1, depth+1):
            expected = sum(h[i] for i in range(3) if i <= k and (k-i) % 2 == 0)
            assert direct_nonsplit(p, k) == expected
        if mass:
            assert tuple(a-b/mass for a, b in zip(g, h)) == (0, sum(g), 0)
        print("p, nonsplit mass, verified depth", p, mass, depth)


def coefficient(q, active):
    value = F(1)
    factors = factor(q)
    if not active <= factors.keys():
        return F(0)
    for p, k in factors.items():
        assert p % 2 and p != 389
        ap = prime_data(p)[0]
        if p in active:
            value *= F((p-1)*(p+1-ap), p*p) if k % 2 else 0
        elif k % 2:
            value *= F(-ap*(p-1), p*p)
        else:
            value *= 1-F(1, p*p)
    return value


def shift_check(m):
    coeffs = {1: F(1)}
    active = set()
    for p, k in factor(m).items():
        ap, mass = prime_data(p)
        if not mass:
            coeffs = {j*p**k: c for j, c in coeffs.items()}
            continue
        active.add(p)
        g = (F(1), F(-ap*(p-1), p*p), F(-1, p*p))
        coeffs = {j*p**(k-1+i): c*gi/sum(g)
                  for j, c in coeffs.items() for i, gi in enumerate(g)}
    for q in range(1, 1001, 2):
        if q % 389 == 0:
            continue
        candidate = sum(c*coefficient(q//j, active)
                        for j, c in coeffs.items() if q % j == 0)
        expected = coefficient(q//m, set()) if q % m == 0 else 0
        assert candidate == expected


def projection_check():
    points = others = 0
    factors = [factor(k) for k in range(1, 501)]
    for b in range(1, 7):
        for a in range(-6, 7):
            if gcd(a, b) != 1:
                continue
            d = delta(a, b)
            if d < 0:
                continue
            square = isqrt(d)**2 == d
            if square:
                points += 1
            else:
                others += 1
            for fs in factors:
                sign = 1
                kronecker = 1
                for p, e in fs.items():
                    if p in (2, 389) or d % p == 0:
                        continue
                    chi = symbol(d, p)
                    _, mass = prime_data(p)
                    if mass and e % 2:
                        centered = 1-F(int(chi == -1), 1)/mass
                        sign *= 1-2*mass+2*mass*centered
                    kronecker *= chi**e
                assert sign == kronecker
                if square:
                    assert sign == 1
    print("Tested split and other real primitive slopes", points, others)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    local_checks()
    shifts = (1, 3, 5, 7, 9, 15, 25, 35, 63, 81, 105, 125, 175)
    for m in shifts:
        shift_check(m)
    print("Verified coefficient shifts", len(shifts))
    projection_check()
