"""Tame cyclic examples on y^2=x(x-10)(x-17). Python 3, standard library."""
from fractions import Fraction
from functools import reduce
from math import gcd
from pathlib import Path
import runpy

tools = runpy.run_path(str(Path(__file__).with_name("prime-selmer.py")))
require = tools["require"]


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)


def bits(v):
    return sum(int(x) << i for i, x in enumerate(v))


def determinant(a):
    # Fraction-free elimination.
    a = [r[:] for r in a]
    den = sign = 1
    n = len(a)
    for i in range(n-1):
        if not a[i][i]:
            k = next((k for k in range(i+1, n) if a[k][i]), None)
            if k is None:
                return 0
            a[i], a[k] = a[k], a[i]
            sign = -sign
        piv = a[i][i]
        for k in range(i+1, n):
            for j in range(i+1, n):
                val = piv*a[k][j] - a[k][i]*a[i][j]
                require(val % den == 0, "determinant division")
                a[k][j] = val // den
        den = piv
    return sign * a[-1][-1]


def norm(c):
    # Multiplication by the polynomial on Z[X]/(1+X+...+X^(d-1)).
    d = len(c)
    return determinant([[c[(i-j) % d] - c[(d-1-j) % d]
                         for j in range(d-1)] for i in range(d-1)])


def check(q, d, g, edge):
    require(q > 2 and all(q % k for k in range(2, q)) and 19040 % q, "good prime")
    prime, = tools["divisors"](d)
    require((q-1) % (2*d) == 0 and prime > 2, d)
    require(len({pow(g, i, q) for i in range(q-1)}) == q-1 and g % q, "generator")
    points = 1 + sum((y*y - x*(x-10)*(x-17)) % q == 0 for x in range(q) for y in range(q))
    require(points % prime, "auxiliary point count")
    degrees = tuple(next(i for i in range(1, d+1) if pow(l, i*((q-1)//d), q) == 1)
                    for l in (2, 5, 7, 17))
    require(degrees[0] == degrees[1] == d and (degrees[3] == d or q == 29), degrees)
    c = [0]*d
    signs = [0]*d
    for i in range((q-1)//2):
        a = pow(g, i, q)
        # Sum over pairs +/-a. The coefficients here are half the full sums.
        val = tools["backward_symbol"](a, q, edge)
        require(val == tools["backward_symbol"](q-a, q, edge), "conjugation")
        c[i % d] += val
        signs[i % d] ^= int(4*min(a, q-a) > q)
    require(sum(c) == 0 and sum(i*x for i, x in enumerate(c)) % prime == 0, "low terms")
    quad = sum(i*(i-1)*x for i, x in enumerate(c)) % prime
    require(quad, "quadratic term")
    power = sum(d//t - 1 for t in degrees)
    product = norm(c)
    require(product == d*d*2**power, (product, d, power))
    sig = rank([(1 << d)-1] + [bits(signs[i:]+signs[:i]) for i in range(d)])
    require(sig == (4 if q == 29 else d), ("signature", q, sig))
    print(q, d, g, q+1-points, degrees, quad, product, sig, c)


# For conductor 29 use the integral basis zeta^1,...,zeta^28 of Q(zeta).
# Each tuple starts with a dummy 0 in slot zero. Multiplication first works
# cyclically and then replaces the constant term by -zeta-...-zeta^28.
one = (0,) + (-1,)*28


def mul(a, b, m=0):
    v = [0]*29
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                v[(i+j) % 29] += x*y
    v = [x-v[0] for x in v]
    return tuple(x % m for x in v) if m else tuple(v)


def product(xs):
    return reduce(mul, xs, one)


def period(i):
    coset = {pow(2, i, 29)*h % 29 for h in (1, 12, 17, 28)}
    return tuple(int(j in coset) for j in range(29))


def dyadic(a):
    v = one
    for _ in range(7):
        v = mul(mul(v, v, 4), a, 4)
    require(all((x-y) % 2 == 0 for x, y in zip(v, one)), "dyadic unit")
    return bits(((v[pow(2, i, 29)]+1)//2) % 2 for i in range(7))


def real_signs():
    # C_i(2 cos t)=2 cos(it). Locate the greatest root of 1+sum C_i.
    def C(x):
        values = [2, x]
        for _ in range(2, 15):
            values.append(x*values[-1]-values[-2])
        return values

    def polynomial(x):
        return 1+sum(C(x)[1:])

    grid = [Fraction(i, 100) for i in range(-200, 201)]
    sign = [polynomial(x) > 0 for x in grid]
    intervals = [(x, y) for i, (x, y) in enumerate(zip(grid, grid[1:]))
                 if sign[i] != sign[i+1]]
    require(len(intervals) == 14, "real roots")
    lo, hi = intervals[-1]
    require(polynomial(lo) < 0 < polynomial(hi), "root bracket")
    for _ in range(30):
        x = (lo+hi)/2
        if polynomial(x) < 0:
            lo = x
        else:
            hi = x
    values = C(lo)
    t = [sum(values[k] for k in range(1, 15) if period(i)[k]) for i in range(7)]
    a = [t[i]-sum(t[(i+j) % 7] for j in range(1, 5)) for i in range(7)]
    # |C_k'| <= k^2 on [-2,2]. There are at most ten summands.
    require(min(map(abs, t+a)) > 10*14**2*(hi-lo), "sign isolation")
    return bits(x < 0 for x in t), bits(x < 0 for x in a)


def rotate(x, i):
    return sum(((x >> j) & 1) << ((j+i) % 7) for j in range(7))


def descent29():
    t = [period(i) for i in range(7)]
    a = [tuple(t[i][k] - sum(t[(i+j) % 7][k] for j in range(1, 5)) for k in range(29))
         for i in range(7)]
    require(product(t) == tuple(-x for x in one), "unit norm")
    require(product(a) in (tuple(n*x for x in one) for n in (-17, 17)), "prime norm")
    s, h = real_signs()
    dt, da = dyadic(t[0]), dyadic(a[0])
    # Multiply by the product of the six other conjugates to evaluate
    # t[0] in each of the seven residue fields at 17.
    w = 0
    for i in range(7):
        b = product(a[:i]+a[i+1:])
        tb = mul(t[0], b)
        value, = [k for k in range(1, 17) if all((x-k*y) % 17 == 0 for x, y in zip(tb, b))]
        w |= int(pow(value, 8, 17) != 1) << i

    # For sigma^i of an element, the conjugate signs shift backwards,
    # its D_2 coefficients shift forwards, and the prime labels move forwards.
    # Use all seven conjugates here to check the entire unit squareclass space.
    cols = [rotate(s, -i) | (rotate(dt, i) << 7) | (rotate(w, i) << 14) for i in range(7)]
    require(rank(cols) == 7, "unit independence")

    def first(x):
        return x ^ rotate(x, 1) ^ rotate(x, 2)

    def second(x):
        return x ^ rotate(x, 2)

    rows = []
    for i in range(7):
        # Columns correspond to t_i in coordinate one, a_i in coordinate
        # one and t_i in coordinate two. The rows are read in three blocks.
        rows.append([rotate(s, -i) | (first(rotate(dt, i)) << 7),
                     rotate(h, -i) | (first(rotate(da, i)) << 7) | (1 << (14+i)),
                     (second(rotate(dt, i)) << 7) | (rotate(w, i) << 14)])
    differences = [rows[i][j] ^ rows[i+1][j] for i in range(6) for j in range(3)]
    size = rank(differences)
    print("29 signs, D2 and 17", s, h, dt, da, w, "unit rank", rank(cols), "descent rank", size)
    require(size == 18, "augmentation descent")


if __name__ == "__main__":
    table = tools["read_table"]()
    for data in [(19, 3, 2), (37, 3, 2), (103, 3, 5), (11, 5, 2), (41, 5, 6),
                 (71, 5, 7), (29, 7, 2), (43, 7, 3), (281, 7, 3), (19, 9, 2), (23, 11, 5)]:
        check(*data, table)
    descent29()
