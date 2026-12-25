"""Exact integer and rational bounds for the first even dyadic layer on 389a."""

from fractions import Fraction as F
from math import factorial


def atan_partial(d, n):
    return sum(F((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(n))


def pi_interval():
    lower = 16*atan_partial(5, 10) - 4*atan_partial(239, 5)
    upper = 16*atan_partial(5, 11) - 4*atan_partial(239, 4)
    assert 3 < lower < upper < F(22, 7)
    return lower, upper


def cm_parameter(multiplier):
    """Radius 1e-10 for the complex exponential at q^multiplier."""
    lo, hi = pi_interval()
    residues = {1: 115, 4: 71}
    r = residues[multiplier]
    real = -2*lo*multiplier/389
    imag = 2*lo*r/389
    assert real**2 + imag**2 < 4
    x, y = F(1), F(0)
    a, b = F(1), F(0)
    for j in range(1, 31):
        a, b = (a*real-b*imag)/j, (a*imag+b*real)/j
        x, y = x+a, y+b
    # The tail is bounded by twice its first majorant term.
    # Moving lo to pi has derivative bounded by 2*(multiplier+r)/389.
    error = F(2**32, factorial(31)) + 2*(multiplier+r)*(hi-lo)/389
    approximations = {1: (-278258099195, 943813724093),
                      4: (385664176769, 854427430936)}
    u, v = approximations[multiplier]
    scale = 10**12
    assert abs(x-F(u, scale))+abs(y-F(v, scale))+error < F(1, 10**10)
    assert u*u+v*v < F(197, 200)**2*scale**2
    assert F(197, 200)+F(1, 10**10) < F(493, 500)
    return u, v, scale


def fourier_coefficients(limit):
    coeff = [0, 1]
    for n in range(2, limit+1):
        p = next(d for d in range(2, n+1) if n % d == 0)
        m = n//p
        if m > 1:
            coeff.append(coeff[p]*coeff[m]
                         - (p*coeff[m//p] if m % p == 0 and p != 389 else 0))
        elif p == 2:
            coeff.append(-2)
        else:
            squares = {i*i % p for i in range(1, (p+1)//2)}
            values = (((4*x**3+4*x**2-8*x+1) % p) for x in range(p))
            coeff.append(-sum(0 if t == 0 else 1 if t in squares else -1
                              for t in values))
    assert coeff[389] == 1
    assert all(abs(a) <= 2*n for n, a in enumerate(coeff))
    return coeff


def imaginary_enclosure(coeff, multiplier):
    u, v, scale = cm_parameter(multiplier)
    # Horner recurrence for sum a_n q^n/n with integer floor at each step.
    x = y = 0
    for n in range(len(coeff)-1, 0, -1):
        x += (coeff[n]*scale)//n
        x, y = (u*x-v*y)//scale, (u*y+v*x)//scale
    rho = F(493, 500)
    # Per-step rounding costs at most 3/scale, the parameter change
    # costs at most 1e-10 times sum 2n rho^(n-1).
    error = (F(3, scale)/(1-rho) + F(2, 10**10)/(1-rho)**2
             + 2*rho**len(coeff)/(1-rho))
    return F(y, scale)-error, F(y, scale)+error


def main():
    coeff = fourier_coefficients(900)
    low0, high0 = imaginary_enclosure(coeff, 1)
    low2, high2 = imaginary_enclosure(coeff, 4)
    assert -3 < low2-high0 < high2-low0 < -F(29, 10)
    print("Certified -3 < Im(F(4 tau_0) - F(tau_0)) < -2.9.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    main()
