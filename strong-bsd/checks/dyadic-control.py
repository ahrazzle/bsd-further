"""Rational certificates for the odd dyadic steps a=3,5,7 at conductor 389."""

from fractions import Fraction as F
from math import factorial
from pathlib import Path
from runpy import run_path

depth = run_path(str(Path(__file__).with_name("dyadic-depth.py")))


def parameter(s):
    lo, hi = depth["pi_interval"]()
    multiplier = 2**s
    residue = (115*multiplier+194) % 389-194
    u = -2*lo*multiplier/389
    v = 2*lo*residue/389
    assert u*u+v*v < 16
    x = a = F(1)
    y = b = F(0)
    for j in range(1, 46):
        a, b = (a*u-b*v)/j, (a*v+b*u)/j
        x, y = x+a, y+b
    scale = 10**12
    error = (F(2*4**46, factorial(46)) + F(2, scale)
             + 2*(multiplier+abs(residue))*(hi-lo)/389)
    assert error < F(1, 10**10)
    r = int(x*scale)
    t = int(y*scale)
    assert r*r+t*t < F(197, 200)**2*scale**2
    assert F(197, 200)+error < F(493, 500)
    return r, t, scale


def enclosure(coeff, s):
    u, v, scale = parameter(s)
    x = y = 0
    for n in range(len(coeff)-1, 0, -1):
        x += (coeff[n]*scale)//n
        x, y = (u*x-v*y)//scale, (u*y+v*x)//scale
    rho = F(493, 500)
    error = (F(3, scale)/(1-rho)+F(2, 10**10)/(1-rho)**2
             + 2*rho**len(coeff)/(1-rho))
    return F(y, scale)-error, F(y, scale)+error


def main():
    coeff = depth["fourier_coefficients"](900)
    bounds = {s: enclosure(coeff, s) for s in range(1, 8)}
    ranges = {3: (163, 165), 5: (-18, -15), 7: (-20, -17)}
    for a, (lower, upper) in ranges.items():
        u, v = (2*bounds[a][i]+2*bounds[a-1][i]+bounds[a-2][i]
                for i in (0, 1))
        assert F(lower, 100) < u < v < F(upper, 100)
        print(f"a={a} gives imaginary part in ({lower}/100, {upper}/100).")
    lo, _ = depth["pi_interval"]()
    assert 4*lo**2 > 13*F(165, 100)**2
    assert sum((2*lo*64/389)**j/factorial(j) for j in range(9)) > F(25, 9)
    x = F(9, 25)
    assert 1-x-2*x*x/(1-x) > x**3*(1+2*x**4/(1-x**4))
    assert x+2*x*x/(1-x)+x**4+2*x**8/(1-x**4) < 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    main()
