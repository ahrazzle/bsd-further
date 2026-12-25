"""Explicit local calculations in cassels-full-pair.md."""
from math import gcd
from itertools import product

A = 681
B = 7081


def tangents(c, alt=False):
    d = A*B*c
    # Coordinates (t,z1,z2,z3), with the missing coordinate set to zero.
    forms = [(-7*d, 0, -c, A*c), (17*d, -A, 0, -A*c), (-10*d, A, c, 0)]
    r, u, v = (5, 857, 39) if c == 1 else (247, 61, 2423)
    points = [(1, 0, 3*A, 236),
              (1, 64, 0, 341) if c == 1 else (1, c, 0, 184),
              (r, c*u, A*v, 0)]
    if alt:
        points = [(t, -x, -y, -z) for t,x,y,z in points]
    out = []
    for f, x in zip(forms, points):
        assert not sum(a*t*t for a, t in zip(f, x))
        row = [a*t for a, t in zip(f, x)]
        g = gcd(*row)
        out.append([v//g for v in row])
    return forms, out


def unit(n, p):
    assert n
    r = 0
    while n % p == 0:
        n //= p
        r += 1
    return r, n


def hilbert(a, b, p):
    if p == 0:
        return int(a < 0 and b < 0)
    r, u = unit(a, p)
    s, v = unit(b, p)
    if p == 2:
        return ((u-1)*(v-1)//4 + r*((v*v-1)//8) + s*((u*u-1)//8)) % 2
    return (r*s*((p-1)//2) + r*int(pow(v, (p-1)//2, p) == p-1)
            + s*int(pow(u, (p-1)//2, p) == p-1)) % 2


def root(a, b, p, e):
    if not a:
        return 0
    assert b % p
    m = p**e
    n = (a * pow(b, -1, m)) % m
    assert n % p
    if p == 2:
        assert n % 8 == 1
        r = 1
        for k in range(3, e):
            if (r*r-n) % (1 << (k+1)):
                r += 1 << (k-1)
    else:
        r = next(i for i in range(1, p) if (i*i-n) % p == 0)
        z = p
        for _ in range(1, e):
            r += z * ((n-r*r)//z * pow(2*r, -1, p) % p)
            z *= p
    assert (r*r-n) % m == 0
    return r


def data(c, p, e):
    # An actual point above a torsion point, infinity or x=d.
    d = A*B*c
    if p and B % p == 0:
        return [0, root(1, A, p, e), root(-1, c, p, e), root(-1, A*c, p, e)]
    if p and A % p == 0:
        return [1, root(10*B*c, 1, p, e), 0, root(7*B, 1, p, e)]
    if p and c % p == 0:
        return [1, 0, root(10*A*B, 1, p, e), root(17*B, 1, p, e)]
    if p:
        return [1, root(B*c, 1, p, e), 3*root(A*B, 1, p, e), 4*root(B, 1, p, e)]
    # Infinity is checked by signs in run().
    return None


def local(c, p, forms, lines, flip):
    e = 32 if p == 2 else 12
    v = data(c, p, e)
    m = p**e
    for f in forms:
        assert not sum(a*t*t for a, t in zip(f, v)) % m
    for signs in (list(product([1,-1], repeat=3))[::flip]):
        x = [v[0]]+[a*t for a, t in zip(signs, v[1:])]
        vals = [sum(a*t for a, t in zip(line, x)) for line in lines]
        if all(v % (p**(e-4)) for v in vals):
            bits = [hilbert(v, b, p) for v, b in zip(vals, [2*A*c, -2*A*c, -1])]
            return bits
    raise ValueError(p)


def run(c, alt):
    forms, lines = tangents(c, alt)
    print('d', A*B*c, 'lines', lines)
    # At x=d all roots are real. Take negative signs (positive if alt). In L2
    # both coefficients are negative, in L3 both are positive.
    sign = -1 if alt else 1
    assert lines[1][0] > 0 and sign*lines[1][1] < 0 and sign*lines[1][3] < 0
    assert lines[2][0] < 0 and sign*lines[2][1] > 0 and sign*lines[2][2] > 0
    parity = 1
    for p in [2,3,5,7,17,73,97,227]+([31,2791] if c != 1 else []):
        a, b = [local(c,p,forms,lines,f) for f in [1,-1]]
        assert sum(a)%2 == sum(b)%2
        print(p, ''.join(map(str,a)), sum(a)%2)
        parity ^= sum(a)%2
    print('total bit', parity)
    assert parity == 1


if __name__ == '__main__':
    for c in (1,86521):
        for alt in (False,True):
            run(c, alt)
