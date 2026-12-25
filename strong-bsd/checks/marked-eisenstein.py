"""Replay the modular area and auxiliary twist in marked-eisenstein.md.

Requires cypari2. All numerical transfers after the integer Hecke coefficients
use scaled Python integers. See the note for rounding and tail bounds.
"""

from math import gcd, isqrt

from cypari2 import Pari


N = 19040
S = 1 << 160
PRIMES = (5, 7, 17)


def atan_reciprocal(n):
    return sum((-1)**k * (S // ((2*k + 1)*n**(2*k + 1)))
               for k in range(128))


PI = 16*atan_reciprocal(5) - 4*atan_reciprocal(239)


def period_square_roots(n):
    a, b = isqrt(17*S*S), isqrt(n*S*S)
    for _ in range(12):
        a, b = (a+b)//2, isqrt(a*b)
    assert abs(a-b) <= 2
    return (PI*S)//a


def multiply(z, w):
    x, y = z
    u, v = w
    return (x*u-y*v)//S, (x*v+y*u)//S


def exponential(z):
    x, y = S, 0
    a, b = S, 0
    for k in range(1, 65):
        a, b = multiply((a, b), z)
        a, b = a//k, b//k
        x += a
        y += b
    return x, y


def dft_positive(values, roots, step=1):
    n = len(values)
    if n == 1:
        return values
    p = next(l for l in (2, *PRIMES) if n % l == 0)
    m = n//p
    blocks = [dft_positive(values[j::p], roots, p*step) for j in range(p)]
    output = []
    for k in range(n):
        x, y = 0, 0
        for j in range(p):
            a, b = multiply(blocks[j][k % m], roots[((j*k) % n)*step])
            x += a
            y += b
        output.append((x, y))
    return output


def fourier_table(width, coefficients):
    angle = (2*PI)//width
    decay, _ = exponential((-angle, 0))
    phase = exponential((0, angle))
    roots = [(S, 0)]
    for _ in range(width-1):
        roots.append(multiply(roots[-1], phase))
    values = [0] * width
    radius = S
    for m in range(1, 12*width + 1):
        radius = radius*decay//S
        values[m % width] += coefficients[m]*radius//m
    return dft_positive([(x, 0) for x in values], roots)


def canonical(c, d):
    """Normalize the odd bottom row projectively modulo N."""
    assert c % 2 and d % 2
    multiplier = pow(c, -1, 32)
    for p in PRIMES:
        z = c if c % p else d
        multiplier += ((pow(z, -1, p)-multiplier) * pow(N//p, -1, p)
                       % p) * (N//p)
    return c*multiplier % N, d*multiplier % N


def fan_step(row):
    c, d = row
    return canonical(2*c-d, c)


def edge(row, tables):
    c, d = row
    q, r = N//gcd(c, N), N//gcd(d, N)
    x, y = tables[q][d*pow(c, -1, q) % q]
    u, v = tables[r][-c*pow(d, -1, r) % r]
    return x-u, y-v


def main():
    pari = Pari()
    pari("default(nbthreads,1)")
    pari.allocatemem(64000000,512000000,silent=True)
    curve = pari.ellinit([0, -27, 0, 170, 0])
    assert int(pari.ellglobalred(curve)[0]) == N
    assert int(pari.ellrootno(curve)) == 1
    coefficients = [0] + [int(a) for a in pari.ellan(curve, 12*N)]
    assert all(abs(a) <= 2*m for m, a in enumerate(coefficients))
    assert [coefficients[p] for p in PRIMES] == [-1, -1, -1]
    assert [p+1-coefficients[p] for p in (13, 19)] == [16, 16]
    widths = [q for q in range(32, N+1, 32) if N % q == 0]
    tables = {q: fourier_table(q, coefficients) for q in widths}
    omega_plus = period_square_roots(7)
    omega_minus = period_square_roots(10)
    area = omega_plus*omega_minus
    assert S//2 < omega_plus < S and S//2 < omega_minus < S
    rows = {(c, d) for c in range(1, N, 32)
            if all(c % p <= 1 for p in PRIMES)
            for d in range(1, N, 2*gcd(c, N))}
    assert len(rows) == 13824
    assert all(canonical(*row) == row for row in rows)
    twice_area = 0
    fan_lengths = []
    while rows:
        first = next(iter(rows))
        row = first
        x, y = 0, 0
        length = 0
        while True:
            rows.remove(row)
            a, b = edge(row, tables)
            twice_area += x*b - y*a
            x += a
            y += b
            length += 1
            row = fan_step(row)
            if row == first:
                break
        assert abs(x) + abs(y) < S >> 50
        fan_lengths.append(length)
    assert abs(twice_area - 2*3072*area) < area >> 25
    a, b = edge((3, 1), tables)
    assert abs(2*b - 8*omega_minus) < S >> 60
    print("oriented triangles", sum(fan_lengths))
    print("fans", len(fan_lengths), "largest", max(fan_lengths))
    print("modular area / elliptic area", twice_area/(2*area))
    print("sqrt(3) L(E_-3,1) / omega_minus", 2*b/omega_minus)


if __name__ == "__main__":
    main()
