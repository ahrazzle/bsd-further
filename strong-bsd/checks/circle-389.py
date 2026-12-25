"""Rational enclosures for the completed 389a form near its center."""
from math import comb, factorial
from fractions import Fraction


def atan_endpoint(d, n):
    """Alternate endpoints for atan(1/d), with n terms."""
    return sum(Fraction((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(n))


def alpha_bounds():
    # Machin's identity, then a comparison after squaring.
    low = 16*atan_endpoint(5, 6) - 4*atan_endpoint(239, 5)
    high = 16*atan_endpoint(5, 7) - 4*atan_endpoint(239, 4)
    assert 389*Fraction(3185, 10000)**2 < (2*low)**2
    assert (2*high)**2 < 389*Fraction(3186, 10000)**2


def check_coeffs():
    a = [0, 1]
    for n in range(2, 28):
        p = next(d for d in range(2, n+1) if n % d == 0)
        m = n//p
        if m == 1:
            hits = sum((y*y + y - x**3 - x*x + 2*x) % p == 0
                       for x in range(p) for y in range(p))
            a.append(p-hits)
        else:
            a.append(a[p]*a[m] - (p*a[m//p] if m % p == 0 else 0))
    assert a[1:13] == [1, -2, -2, 2, -3, 4, -5, 0, 1, 6, -4, -4]
    assert a[13:] == [-3, 10, 6, -4, -6, -2, 5, -6, 10, 8, -4, 0, 4, 6, 4]
    return tuple(a[1:])


def arc_bounds(data):
    # Bernstein coefficients and geometric series tails in flag-volume.md.
    r, z = Fraction(73, 100), Fraction(2, 5)
    derivative = [(n-1)*a*r**(n-2)/comb(25, n-2)
                  for n, a in enumerate(data, 1) if n >= 2]
    assert max(sum(c*comb(j, i) for i, c in enumerate(derivative))
               for j in range(26)) == -2
    tail = 4/(1-r)**3 - sum(2*n*(n-1)*r**(n-2) for n in range(2, 28))
    assert 0 < tail < Fraction(191, 100)
    value = 2/(1-z)**2 + sum((a-2*n)*z**(n-1) for n, a in enumerate(data, 1))
    assert value < -Fraction(4, 100)
    assert z-z*z+2*z**3/(1-z) < Fraction(1, 2)
    print("Real arc derivative, sign and height bounds passed.")


def main():
    alpha_bounds()
    coefficients = check_coeffs()
    arc_bounds(coefficients)
    data = coefficients[:12] + (-360,)
    m, d = 128, 10**21
    k = 10**4*m
    # Lower and upper bounds on exp(-alpha/m), scaled by d.
    low = d-(3186*d+k-1)//k
    high = d-(3185*d)//k+(3185**2*d+2*k*k-1)//(2*k*k)

    def advance(x, y):
        return x*low//d, (y*high+d-1)//d

    def horner(x, coeffs):
        value = 0
        for coefficient in reversed(coeffs):
            value = (value+coefficient*d)*x//d
        return value

    pos = tuple(max(0, a) for a in data)
    neg = tuple(max(0, -a) for a in data)
    x = y = d
    for _ in range(m):
        x, y = advance(x, y)
    assert 100*y < 73*d
    # sum_{n >= 13} 2n q^n <= 26 q^13/(1-q)^2 < 360 q^13
    assert 26*100**2 < 360*27**2
    log_l = log_h = main_lower = error_upper = 0
    for j in range(m, 64*m):
        nx, ny = advance(x, y)
        log_h += (d+j-1)//j
        l2 = log_l**2//d
        h2 = (log_h**2+d-1)//d
        # K(y) = y + 1/y - 2, at the upper endpoint.
        kernel = (d*(j+1-m)**2+(j+1)*m-1)//((j+1)*m)
        plus_l = horner(nx, pos)
        minus_h = horner(y, neg)+len(data)
        plus_h = horner(y, pos)+len(data)
        main_lower += plus_l*l2-minus_h*h2
        error_upper += (plus_h+minus_h)*(kernel-l2)
        log_l += d//(j+1)
        x, y = nx, ny
    scale = m*d*d
    assert 100*main_lower > 221*scale
    assert 100*error_upper < 194*scale
    # Both infinite tails are smaller than 1/100000.
    assert 64*3185 > 20*10000
    assert sum(Fraction(20**j, factorial(j)) for j in range(40)) > 10**8
    assert 3*(Fraction(64*10, 3)+Fraction(100, 9)) < 1000
    print("On [1,64], A >", main_lower/scale, "and J <", error_upper/scale,
          "(rounded display).")
    print("With both tails, A > 2.20 and J < 1.95.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    main()
