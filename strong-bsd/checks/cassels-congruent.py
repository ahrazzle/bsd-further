"""Exact 2-descent checks for y^2 = x^3 - x over real quadratic fields.
See cassels-congruent.md for the completeness argument.
"""
from math import isqrt

# (p,a,b,h) certifies that (a+b sqrt(p))/2 generates a prime above 2
# to the odd power h. All primalities and norm identities are rechecked.
FIELDS = [
    (769, 146613, 5287, 1),
    (7681, 259, 3, 9),
    (10753, 52989, 511, 1),
    (12289, 111, 1, 3),
    (14593, 502655, 4161, 5),
    (15361, 34827, 281, 1),
    (22273, 143421, 961, 1),
    (36097, 24129, 127, 5),
    (37633, 25025, 129, 5),
    (43777, 222411, 1063, 1),
]


COMPOSITES = [(7, 439), (23, 167), (31, 223),
              (11, 419), (19, 283), (11, 1187)]


def prime(n):
    return n >= 2 and all(n % l for l in range(2, isqrt(n)+1))


def convergents(p):
    """Candidates for the small-norm identities, always verified separately."""
    start = isqrt(p)
    m, d, a = 0, 1, start
    x0, x = 0, 1
    y0, y = 1, 0
    for _ in range(1000):
        x0, x = x, a*x+x0
        y0, y = y, a*y+y0
        yield x, y, x*x-p*y*y
        m = d*a-m
        d = (p-m*m)//d
        a = (start+m)//d



def root_at_two(p, precision):
    """Choose the 2-adic square root that is 1 modulo 4."""
    r = 1
    for k in range(3, precision+1):
        if (r*r-p) % (1 << (k+1)):
            r += 1 << (k-1)
    assert (r*r-p) % (1 << (precision+1)) == 0 and r % 4 == 1
    return r


def squareclass(x, denominator=0):
    """Q2*/Q2*2 in bits for -1, 2, 5, with denominator 2^denominator."""
    assert x
    valuation = (abs(x) & -abs(x)).bit_length()-1
    odd = (x >> valuation) % 8
    unit = {1: 0, 7: 1, 5: 4, 3: 5}[odd]
    return unit | (((valuation-denominator) % 2) << 1)


def span(generators):
    result = {0}
    for v in generators:
        result |= {z ^ v for z in result}
    return result


# Encode the two Kummer coordinates x and x-1 in consecutive triples of bits.
LOCAL_TWO = span([squareclass(-1) | (squareclass(-1) << 3),
                  squareclass(2) << 3, squareclass(-3, 2) << 3])
assert len(LOCAL_TWO) == 8


def descent(p, a, b, h, unit):
    assert p % 768 == 1
    assert a > 0 and b > 0 and a % 2 and b % 2 and h % 2
    norm4 = a*a-p*b*b
    assert abs(norm4) == 1 << (h+2)
    x, y, signs = unit
    r = root_at_two(p, h+5)
    # For each generator, pack the two Q2 squareclasses followed by two signs.
    # The last generator has signs (+,sign norm).
    def pack(plus, minus, signs, denominator=0):
        return (squareclass(plus, denominator)
                | (squareclass(minus, denominator) << 3) | (signs << 6))

    localizations = [pack(-1, -1, 3), pack(x+y*r, x-y*r, signs),
                     pack(2, 2, 0), pack(a+b*r, a-b*r, 2*(norm4 < 0), 1)]
    # Preserve multiplicities if different global classes look identical locally.
    images = [0]
    for generator in localizations:
        images += [z ^ generator for z in images]
    accepted = []
    for i, first in enumerate(images):
        for j, second in enumerate(images):
            if (first >> 6) != (second >> 6):
                continue
            for offset in (0, 3):
                pair = ((first >> offset) & 7) | (((second >> offset) & 7) << 3)
                if pair not in LOCAL_TWO:
                    break
            else:
                accepted.append((i, j))
    return accepted


def pairing_bit(p):
    # Independently evaluate the primitive of chi_2 cup chi_{-1}.
    i = next(j for j in range(1, p) if (j*j+1) % p == 0)
    residue = pow(1+i, (p-1)//2, p)
    assert residue == pow(1-i, (p-1)//2, p) and residue in (1, p-1)
    return int(residue == p-1)


def composite_certificates(p, q):
    n = p*q
    assert prime(p) and prime(q) and p != q and p % 8 == q % 8
    assert p % 8 in (3, 7) and n % 768 == 1
    ramified = False
    split = None
    for x, y, norm in convergents(n):
        if abs(norm) in (p, 4*p):
            assert norm == x*x-n*y*y
            assert abs(norm) == p or (x-y) % 2 == 0
            ramified = True
        z = abs(norm)
        if z >= 8 and z & (z-1) == 0 and x % 2 and y % 2:
            h = z.bit_length()-3
            if h % 2:
                split = x, y, h
        if ramified and split:
            return split
    raise ValueError("missing principal ideal certificate")


def main():
    print("D       h  dim U  dim C  descent  predicted")
    for p, a, b, h in FIELDS:
        assert prime(p)
        x, y = next((x, y) for x, y, norm in convergents(p) if norm == -1)
        assert x*x-p*y*y == -1
        actual = len(descent(p, a, b, h, (x, y, 2)))
        bit = pairing_bit(p)
        radical = 1 if bit else 4
        predicted = 4 * (4 * 4 * radical // 16)
        print(f"{p:5d}  {h:2d}     2      {2*(1-bit)}    {actual:5d}    {predicted:5d}")
        assert actual == predicted
    for p, q in COMPOSITES:
        a, b, h = composite_certificates(p, q)
        actual = len(descent(p*q, a, b, h, (p, 0, 0)))
        # Localize (-1,-1) and (1,2) at both ramified primes.
        survived = []
        for i in range(4):
            first = (-1)**(i & 1)
            second = first * 2**(i >> 1)
            if all(pow(z, (l-1)//2, l) == 1 for l in (p, q) for z in (first, second)):
                survived.append(i)
        dim = len(survived)-1
        assert dim in (0, 1)
        predicted = 4 * (16 * len(survived)**2 // 16)
        print(f"{p*q:5d}  {h:2d}     {dim}      {dim}    {actual:5d}    {predicted:5d}")
        assert actual == predicted


if __name__ == "__main__":
    main()
