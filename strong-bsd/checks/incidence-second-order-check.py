"""Checks for incidence-second-order.md, using a split (2,2) model and synthetic traces."""
from collections import Counter
from fractions import Fraction as Fr
from math import sqrt


# A direction (a, j) stands for (a:1) if j=0 and (1:a) otherwise.
def form(v, w):
    a, b = (v[0], 1) if v[1] == 0 else (1, v[0])
    c, d = (w[0], 1) if w[1] == 0 else (1, w[0])
    return a*a*d*d - a*b*c*c - b*b*d*(c+d)


def project(v, p, r):
    return (v[0] % p**r, v[1]) if r else (0, 0)


def lifts(v, p, m):
    return [(v[0]+j*p**m, v[1]) for j in range(p)]


def finite(p, depth):
    directions = [(a, 0) for a in range(p)] + [(0, 1)]
    edges = [(v, w) for v in directions for w in directions if form(v, w) % p == 0]
    n, l = len(edges), Fr(1, p)
    b = Fr(n, p+1)
    d1 = list(Counter(v for v, w in edges).values()).count(1)
    d2 = list(Counter(w for v, w in edges).values()).count(1)
    levels = [1] + [(p+1)*p**(r-1) for r in range(1, depth+1)]
    readings, prev = [], Fr(0)
    for m in range(1, depth+1):
        k = levels[m]
        assert len(edges) == n*p**(m-1)
        matrix = {}
        for r in range(m+1):
            for s in range(m+1):
                cells = Counter((project(v, p, r), project(w, p, s)) for v, w in edges)
                matrix[r, s] = Fr(levels[r]*levels[s]*sum(c*c for c in cells.values()),
                                  len(edges)**2)
        mixed = Fr(0)
        for r in range(1, m+1):
            for s in range(1, m+1):
                diff = (matrix[r, s]-matrix[r-1, s]-matrix[r, s-1]+matrix[r-1, s-1])
                assert diff >= 0
                mixed += diff
        local = mixed*l**m/(1+l)**2
        bm = local*n/p
        assert bm == 1-(4-b+Fr(d1+d2, n)*((m-1)*(p-1)-1))/k
        assert 0 < bm < 1
        if m > 1:
            assert bm-prev >= (1-l)*(2-b)/levels[m-1]
        prev = bm
        readings.append(local)
        if m >= 3:
            assert local-2*l*readings[-2]+l*l*readings[-3] == (1-l)**2*Fr(p, n)
        if m < depth:
            edges = [(x, y) for v, w in edges for x in lifts(v, p, m)
                     for y in lifts(w, p, m) if form(x, y) % p**(m+1) == 0]
    print("p", p, "n", n, "branches", d1, d2, "depth", depth, "finite identities passed")


def asymptotic(p, ap, t):
    l = 1/p
    q = t*t
    f = lambda x: 1-l*ap*x+l*x*x
    omega = f(1)/(1+l)**2
    weight = total = v = 1.
    a = c = e = 0.
    for _ in range(100000):
        z = v*q
        weight *= (t*(1-l*l*v)*(1-l*l*z*z)*f(v)
                   /((1-z)*(1-l*l*v*v)*f(l*q*v)))
        e = l*((1+l)*(v-z)+(1+l*z)*(1-v)*e)/((1-l*l*z)*(1+l*v))
        beta = z*(1+l)**2/(1+l*z)**2
        total += weight*(beta+2*(1-beta)*e+(1-beta)**2*e*e/beta)
        a += weight*(1-beta)*e*(1-e)
        c += weight*(1-beta)*e*e/beta
        v = z
        if weight < 1e-18*total and z < 1e-14:
            break
        if total > 1e150:
            weight /= total
            a /= total
            c /= total
            total = 1.
    else:
        raise ArithmeticError("diagonal tail")
    eta = a/(total*omega)
    xi = c/(total*omega)
    target = 2*l*(1+l)/((1-l)*f(1))
    second = 4*l*l/((1-l)**2*f(1))
    return max(abs(eta/((1-t)*target)-1), abs(xi/((1-t)**2*second)-1))


def main():
    for p in (3, 5, 7, 11, 13, 17, 19):
        finite(p, 4 if p <= 7 else 3)
    errors = []
    for p in (3, 7, 17, 101):
        for ap in (-int(2*sqrt(p)), 0, int(2*sqrt(p))):
            lo, hi = (asymptotic(p, ap, t) for t in (.996, .999))
            assert hi < lo and hi < .1
            errors.append(hi)
    print("max relative error approaching (4) at t=.999", max(errors))


if __name__ == "__main__":
    main()
