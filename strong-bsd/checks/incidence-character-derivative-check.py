"""Exact calculations for incidence-character-derivative.md."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod


def local(p, a, x):
    # The derivative is divided by log p. At v=0 take y=p**(-v)=1, dy=-1.
    lam = Q(1, p)
    h = g = dh = dg = test_deriv = 0
    for e in (-1, 1):
        f = 1-lam*a*e+lam
        df = lam*(a*e-2)
        t = (1-x*e)*(1-lam*x*e)
        dt = 2*lam*x*e*(1-x*e)
        assert t >= 0
        h += 1/f
        g += t/f
        dh -= df/(f*f)
        dg -= t*df/(f*f)
        test_deriv += dt/f
    assert g/h == 1-lam*a*x+lam*x*x
    score = (dg+test_deriv)/g-dh/h
    assert score == (a*x-2*x*x)/(p-a*x+x*x)
    if x == 1:
        assert ((p+1)*score+2)/(1+score) == a
    # An arbitrary common analytic prefactor and unequal logarithmic sample sizes.
    c, dc, big, small = Q(7, 3), Q(9, 5), Q(29), Q(23)
    def mean(value, derivative, size):
        return size*c*value + dc*value + c*derivative
    def slope(value, derivative):
        return (mean(value, derivative, big)-mean(value, derivative, small))/(big-small)
    assert slope(g, dg) == c*g
    assert slope(h, dh) == c*h
    check = (mean(g, dg, big)/slope(g, dg)-mean(h, dh, big)/slope(h, dh)
             + slope(test_deriv, Q(1))/slope(g, dg))
    assert check == score


nc = 0
for p in (3, 5, 7, 13, 17, 41, 101):
    for a in range(-isqrt(4*p), isqrt(4*p)+1):
        for i in range(8):
            local(p, a, Q(i, 7))
            nc += 1

ni = 0
for k in range(2, 11):
    nodes = [4+Q(j, k) for j in range(k)]
    for value in map(Q, (-2, -1, 0, 1, 2)):
        weights = [prod((value-y)/(x-y) for y in nodes if x != y) for x in nodes]
        for r in range(k):
            assert sum(v*x**r for x, v in zip(nodes, weights)) == value**r
            ni += 1

nf = 0
for u, d1, d2, d3, n, index, delta in product((1, 2, 4), (1, 2, 4),
                                               (1, 2, 4), (1, 2, 4),
                                               (1, 2, 3), (1, 2, 4), (0, 1)):
    a = Q(index*d3*u, d1*d2)
    b = 2**n*u*u/a
    reg_factor = Q(2**n, index*index)
    sha_factor = (a/b)*2**delta*Q(16)
    assert reg_factor*sha_factor/(2**delta*d3*d3) == Q(16, (d1*d2)**2)
    nf += 1
print(f"{nc} local and slope checks, {ni} interpolation, {nf} formal field cancellations")
