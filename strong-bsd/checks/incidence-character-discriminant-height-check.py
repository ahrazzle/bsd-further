#!/usr/bin/env python3
"""Quintic discriminant and exact contact theta checks on y^2 = x(x-10)(x-17)."""
from fractions import Fraction as Fr
from itertools import combinations, product
from math import gcd, lcm, prod, exp, fsum, pi, sqrt


def add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u:
        if y == -v:
            return None
        m = (3*x*x - 54*x + 170)/(2*y)
    else:
        m = (y-v)/(x-u)
    z = m*m + 27 - x - u
    return z, m*(x-z) - y


def point(x, y):
    assert y*y == x*(x-10)*(x-17)
    return (Fr(x), Fr(y))


def neg(P):
    return P if P is None else (P[0], -P[1])


GEN = tuple(point(*xy) for xy in ((1, 12), (8, 12), (0, 0), (10, 0)))

def normalize(P):
    d = gcd(*P)
    sgn = 1 if next(x for x in P if x) > 0 else -1
    return tuple(sgn*x//d for x in P)


BAD = (2, 5, 7, 17)


def multiply(k, P):
    if k < 0:
        return multiply(-k, neg(P))
    if k == 0:
        return None
    return add(P, multiply(k - 1, P))


def combination(coefficients):
    P = None
    for a, g in zip(coefficients, GEN):
        P = add(P, multiply(a, g))
    return P


def kernel(rows):
    rows = [list(map(Fr, row)) for row in rows]
    i = 0
    cols = []
    for j in range(5):
        nz = next((h for h in range(i, 5) if rows[h][j]), None)
        if nz is None:
            continue
        cols.append(j)
        rows[i], rows[nz] = rows[nz], rows[i]
        rows[i] = [u/rows[i][j] for u in rows[i]]
        for h in range(5):
            if h != i and rows[h][j]:
                rows[h] = [x-rows[h][j]*y for x, y in zip(rows[h], rows[i])]
        i += 1
    assert len(cols) == 4
    v = [Fr(0)]*5
    k = next(j for j in range(5) if j not in cols)
    v[k] = Fr(1)
    for i, j in enumerate(cols):
        v[j] = -rows[i][k]
    d = lcm(*(x.denominator for x in v))
    return normalize(tuple(int(d*x) for x in v))


def quintic(D):
    rows = []
    for x, y in sorted(set(D)):
        r = D.count((x, y))
        # Coefficients of y(x+u) through u^(r-1) by squaring.
        Y = [y]
        for i in range(1, r):
            c = [0, 3*x*x-54*x+170, 3*x-27, 1, 0][i]
            Y.append((c - sum(Y[j]*Y[i-j] for j in range(1, i)))/(2*y))
        for i in range(r):
            rows.append((int(i == 0), [x, 1, 0, 0, 0][i], Y[i],
                         [x*x, 2*x, 1, 0, 0][i],
                         x*Y[i]+(Y[i-1] if i else 0)))
    s = kernel(rows)
    a, b, c, d, e = s
    assert e and all(sum(x*y for x, y in zip(row, s)) == 0 for row in rows)
    for t in range(6):
        assert (a+b*t+d*t*t)**2-t*(t-10)*(t-17)*(c+e*t)**2 == \
               -e*e * prod(t-x for x, y in D)
    res = a*e*e-b*c*e+d*c*c
    assert res
    # Value of the extended unit for globally primitive abscissa lifts.
    rho = Fr(e**16, res**2)
    for P, Q in combinations(D, 2):
        R = add(P, neg(Q))
        if R is None:
            rho *= (2*P[1])**2
        else:
            rho *= (P[0]-Q[0])**2/R[0].denominator
    pred = 1
    for p in BAD:
        n = sum((x.numerator-(10 if p==7 else 0)*x.denominator) % p == 0 for x, y in D)
        assert n % 2 == 0
        pred *= p**(n*n//2)
    assert rho == pred
    return rho


def quintic_samples():
    points = [combination(v) for v in product(range(-1, 2), range(-1, 2), range(2), range(2))]
    points = [P for P in points if P and P[1]]
    result = []
    for counts in ((1,1,1,1), (2,1,1), (2,2), (3,1), (4,)):
        n = 0
        for chosen in combinations(points, len(counts)):
            D = [P for P, k in zip(chosen, counts) for _ in range(k)]
            last = None
            for P in D:
                last = add(last, neg(P))
            if not last or not last[1] or last in D:
                continue
            D.append(last)
            if any(neg(P) in D for P in D):
                continue
            quintic(D)
            n += 1
            if n == 20:
                break
        result.append(n)
    return result

def quotient_tests():
    # Finite Kummer-label fibers on Z^2 + C_2 + C_6.
    total = 0
    for m in range(5, 17):
        for order in (2, 6):
            d = gcd(order, m)
            for u, v in product(range(order), repeat=2):
                pairs = [(T, P) for T, P in product(range(d), range(order))
                         if (T-(m*P+u+v)) % order == 0]
                assert len(pairs) == d and len(set(T for T, P in pairs)) == 1
                total += 1
        for u, v in product(range(-10,11), repeat=2):
            T = (u+v) % m
            P = (T-u-v)//m
            assert m*P+u+v == T
            values = [P]*(m-2)+[P+u,P+v]
            assert sum((x-y)**2 for x, y in combinations(values,2)) == \
                   (m-2)*(u*u+v*v)+(u-v)**2
            total += 1
    return total


def inner(u, v):
    x, y = u
    a, b = v
    return 3*x*a + x*b+y*a+5*y*b


def theta_tests():
    # Height matrix [[3,1],[1,5]], determinant 14. Compare the two sides
    # after truncation for tau=m*t in the central range.
    R = 14
    points = list(product(range(-7,8), repeat=2))
    worst = 0.0
    for m in (5, 8, 23):
        heights = []
        for u, v in product(points, repeat=2):
            a = (m-1)*(inner(u,u)+inner(v,v))-2*inner(u,v)
            heights.append(a/sqrt(m*(m-2)))
        for tau in (2.5, 3.1, 4.2, 5.0):
            lhs = fsum(exp(-pi*x/tau) for x in heights)
            rhs = tau*tau/R*fsum(exp(-pi*x*tau/R) for x in heights)
            worst = max(worst, abs(lhs-rhs))
    assert worst < 1e-12
    return worst


if __name__ == "__main__":
    samples = quintic_samples()
    assert samples == [20]*5
    print("quintics by multiplicity", samples)
    print("Kummer fibers and contact identities", quotient_tests())
    print("largest truncated theta difference", theta_tests())
