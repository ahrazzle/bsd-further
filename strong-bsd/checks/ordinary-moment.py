"""The first two coefficients on the 5-primary ring-class tower at conductor 1088.

Run with Python 3.10 or later, with assertions enabled. Run heegner-1088.py
separately for its field, cycle and modular-form checks.
"""

from functools import cache
from math import comb
from pathlib import Path
from runpy import run_path
from struct import Struct

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate assertions")

source = Path(__file__).with_name("heegner-1088.py")
if not source.exists():
    source = source.parent / "determinant-example" / source.name
data = run_path(str(source))
Field, VERTICES, TERMS, DEGREES = map(data.__getitem__, ("Field", "VERTICES", "TERMS", "DEGREES"))
b = [Field((n // 5**j) % 5 for j in range(7)) for n in VERTICES]
ZERO, ONE = Field(0), Field(1)

# All series are modulo u^15, u = (z - z^(-1))/(2 sqrt(2)).
# H = (z + z^(-1))/2.  The operator D = z d/dz is H d/du / sqrt(2).
H = [1, 0, 1, 0, 2, 0, 3, 0, 0, 0, 4, 0, 4, 0, 3]


def product(a, b):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(15)]


def scale(a, c):
    return [x*c for x in a]


def add(a, b):
    return [x+y for x, y in zip(a, b, strict=True)]


def derivative(a):
    return product([a[i]*i for i in range(1, 15)] + [ZERO], H)


def compose(a, f):
    assert f[0] == 0
    powers = [[1] + [0]*14]
    for _ in range(14):
        powers.append(product(powers[-1], f))
    return [sum(a[i]*powers[i][j] for i in range(j+1)) for j in range(15)]


# Acceleration only for the 546-term polynomial. Pack T^j u^i in slot 13i+j.
# Products have T-degree at most 12 and coefficients at most 105*4^2 < 2^16.
# Mask away u^15 and higher, then reduce the T-polynomials in the given field.
INPUT = Struct("<7H12x")
OUTPUT = Struct("<13H")
SIZE = OUTPUT.size * 15
MASK = (1 << (8*SIZE)) - 1


def packed(a):
    return int.from_bytes(b"".join(INPUT.pack(*row) for row in a), "little")


def fast_product(a, b):
    value = (packed(a) * packed(b)) & MASK
    out = []
    for coeffs in OUTPUT.iter_unpack(value.to_bytes(SIZE, "little")):
        row = list(coeffs)
        for j in range(12, 6, -1):
            high = row[j]
            for k, m in enumerate(Field.modulus):
                row[j-7+k] -= high*m
        out.append(Field(x % 5 for x in row[:7]))
    return out


def first_disk():
    # H b' = b^2 - 1/2. The free coefficient at u^5 may be set to zero.
    a = [b[0]]
    for i in range(14):
        rhs = sum(a[j]*a[i-j] for j in range(i+1)) - 3*int(i == 0)
        known = sum((i-j+1)*a[i-j+1]*H[j] for j in range(1, i+1))
        if i in (4, 9):
            assert rhs == known
            # The 70-step endpoint check below fixes the u^10 coefficient.
            a.append(ZERO if i == 4 else Field((4, 1, 1, 3, 0, 3, 2)))
        else:
            a.append((rhs-known)*pow(i+1, -1, 5))
    return a


def next_disk(i, a):
    # Lift r^3+r+a=0 along the chosen edge. The next parameter is 2a-r.
    r = [2*b[i % 70] - b[(i+1) % 70]]
    jacobian = 3*r[0]*r[0]+1
    assert jacobian != ZERO
    inverse = jacobian**(5**7-2)
    for j in range(1, 15):
        known = sum(r[k]*r[h]*r[j-k-h] for k in range(j)
                    for h in range(j) if 0 <= j-k-h < j)
        r.append((-a[j]-known)*inverse)
    assert add(add(product(product(r, r), r), r), a) == [ZERO]*15
    return add(scale(a, 2), scale(r, -1))


def build_disks():
    assert [x % 5 for x in product(H, H)] == [1, 0, 2] + [0]*12
    disks = [first_disk()]
    for i in range(69+6+33):
        disks.append(next_disk(i, disks[-1]))
    for i, a in enumerate(disks):
        assert a[0] == b[i % 70]
        rhs = scale(product(a, a), pow(2, -i, 5))
        rhs[0] -= pow(2, -i-1, 5)
        assert derivative(a) == rhs
        assert fast_product(a, disks[0]) == product(a, disks[0])
    assert disks[70] == [(-1)**j*x for j, x in enumerate(disks[0])]
    # u(z^19) = u(z^(-6)) = -u - u^11 + u^5 H modulo u^15.
    change = [0, 4, 0, 0, 0] + H[:10]
    change[11] = (change[11] - 1) % 5
    fourth = [x % 5 for x in product(scale(H, 4), [0, 1, 0, 4]+[0]*11)]
    assert [x % 5 for x in compose(fourth, change)] == [0, 1]+[0]*13
    return disks, [compose(a, change) for a in disks]


def primitive(i, disks, disks17):
    # E_6(d tau) divided by sqrt(2), after pullback to the common disk.
    def value(d):
        e = int(d % 17 == 0)
        j = (d // 17**e).bit_length()-1
        assert d == 2**j * 17**e
        return scale((disks17 if e else disks)[i+j+33*e], (-1)**j)

    factors = {}
    for tag, d in zip("abcdefghijklm", DEGREES, strict=True):
        k = 17 if d == 64 else 2
        factors[tag] = add(value(d), scale(value(k*d), -k))

    @cache
    def monomial(word):
        if not word:
            return [ONE]+[ZERO]*14
        if len(word) == 1:
            return factors[word]
        return fast_product(monomial(word[:-1]), factors[word[-1]])

    num, den = [ZERO]*15, [ZERO]*15
    for token in TERMS:
        target = den if token.endswith("F") else num
        word = token[1:].removesuffix("F")
        for j, val in enumerate(monomial(word)):
            target[j] += val*int(token[0])*2**(len(word)//2)
    monomial.cache_clear()
    assert den[0] != ZERO
    inverse = den[0]**(5**7-2)
    r = []
    for j in range(15):
        r.append((-num[j]-sum(den[k]*r[j-k] for k in range(1, j+1))) * inverse)
    # f = r/sqrt(2), theta_i = 2^i D, and (sqrt(2))^(-4) = 4 mod 5.
    return scale(derivative(derivative(derivative(r))), 4*pow(2, 3*i, 5))


def log6(x):
    return ((x**4-1)//5)*4 % 5 if x % 5 else 0


def check_labels():
    # The two ratios are the connected action divided by the etale action.
    assert 19**2 + 151 == 4*2**7
    assert 3**2 + 151 == 4*2**3*5
    assert 60 % 7 == (-3) % 7
    assert (-7)**2 % 25 == -151 % 25 and (3-(-7)) % 5 == 0
    assert (19+1) % 4 == (3+1) % 4 == (338595-11*5069) % 4 == 0

    def ratio(a, b):
        return (a-7*b)*pow(a+7*b, -1, 25) % 25

    alpha = ratio(19, -1)
    beta = ratio(338595, 11*5069)
    assert (alpha, beta) == (23, 4)
    assert pow(alpha, 10, 25) == 24 and pow(beta, -1, 25) == 19
    assert log6(6) == 1 and log6(alpha)*pow(7, -1, 5) % 5 == 1

    def second(x):
        return comb((-log6(x)) % 5, 2) % 5

    def differences(fn):
        return [sum((-1)**(n-x)*comb(n, x)*fn(x) for x in range(n+1)) % 5
                for n in range(25)]

    assert differences(log6) == [0,0,2,3,0,0,1,1,1] + [0]*16
    assert differences(second) == [0,0,3,1,3,0,1,0,3,0,0,1,2] + [0]*12

    def weight(fn, n):
        numerator = sum((-1)**j*comb(n, j)*fn(n-2*j) for j in range(n+1))
        if n % 2:
            assert numerator % 5 == 0
            return 0
        return numerator * pow(8, -(n//2), 5) % 5

    assert [weight(log6, n) for n in range(15)] == [0,0,3,0,3,0,2,0,1,0,0,0,0,0,0]
    assert [weight(second, n) for n in range(15)] == [0,0,2,0,4,0,1,0,0,0,0,0,3,0,0]


def check_minus_point():
    # Reduction of R at the prime over 43 where sqrt(-151) is 8.
    p = 43
    assert (8**2+151) % p == 0
    assert p+1-data["trace"](p) == 40
    x, y = -303*pow(49, -1, p) % p, 60*8*pow(343, -1, p) % p
    for _ in range(3):
        slope = (3*x*x+2*x-25)*pow(2*y, -1, p)
        u = (slope*slope-2*x-1) % p
        x, y = u, (slope*(x-u)-y) % p
    assert (x, y) == (28, 4)


def main():
    check_labels()
    check_minus_point()
    disks, disks17 = build_disks()
    series = [primitive(i, disks, disks17) for i in range(70)]
    centers = sum(a[0] for a in series)
    indexed = sum(i*a[0] for i, a in enumerate(series))
    first = [3*a[2]+3*a[4]+2*a[6]+a[8] for a in series]
    second = [2*a[2]+4*a[4]+a[6]+3*a[12] for a in series]
    assert (centers, indexed, sum(first)) == (ZERO, Field(4), Field(2))
    assert indexed-sum(first) == Field(2)
    assert data["trace"](11) == -2 and (-2-2) % 5 == 1
    # Genuine exponent 1 and tame exponent 2 on the exceptional quotient.
    assert 3*indexed-sum(first) == ZERO
    quadratic = sum(comb(3*i, 2)*a[0] - 3*i*first[i] + second[i]
                    for i, a in enumerate(series))
    assert quadratic == ONE
    print("Center sum 0, indexed sum 4, logarithmic moment sum 2 mod 5")
    print("First coefficient 2 mod 5, conductor 11 trace factor 1 mod 5")
    print("Exceptional quotient coefficients 0, 0, 1 mod 5")


if __name__ == "__main__":
    main()
