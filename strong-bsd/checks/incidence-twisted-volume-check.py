"""Finite tests for incidence-twisted-volume.md.
E has equation Y^2 = X^3-X+1 and T=(0,1).
"""
from fractions import Fraction as Fr
from math import gcd, isqrt, prod


def legendre(x, p):
    t = pow(x, (p-1)//2, p)
    return -1 if t == p-1 else t


def incidence(v, w):
    a, b = v
    c, d = w
    return a*a*c*c+2*a*b*c*d-4*b*b*c*d+b*b*d*d-4*a*b*d*d


def local(p):
    directions = [(i, 1) for i in range(p)] + [(1, 0)]
    roots = [i for i in range(p) if (i**3-i+1) % p == 0]
    branches = [(i, 1) for i in roots] + [(1, 0)]
    b = len(branches)
    trace = -sum(legendre(i**3-i+1, p) for i in range(p))
    rows = []
    edges = 0
    for v in directions:
        vals = [legendre(incidence(v, w), p) for w in directions]
        rows.append(sum(vals))
        assert rows[-1] == (p if v in branches else 0)
        edges += vals.count(0)
    assert sum(rows) == p*b
    assert edges == p+1-trace
    l = Fr(1, p)
    for y in (Fr(1), Fr(-1), Fr(1, 2), Fr(-1, 2), Fr(3, 5)):
        f = 1-l*trace*y+l*y*y
        den = (1-l*y)*(1-l*y*y)*f
        res = (1-l)*((1+l)*(1-l*y)-l*trace*(y-l))/den
        corr = l*(1-y*y)*(l*trace*(1+y-l*(1+y*y))-l*(1+y*y)*(1-l*y))
        assert res-1 == corr/den
        if abs(y) == 1:
            assert res == 1
    return b


def prime_divisors(n):
    fac = []
    for p in range(2, 1+isqrt(n)):
        while n % p == 0:
            fac.append(p)
            n //= p
    if n > 1:
        fac.append(n)
    return set(fac)


def odd_symbol(d, value, p):
    a = int(d % p == 0)
    b = 0
    while value % p == 0:
        value //= p
        b += 1
    return ((-1)**(a*b*((p-1)//2))
            * legendre(d//p**a, p)**b * legendre(value, p)**a)


def main():
    primes = (5, 7, 11, 13, 17, 19, 29, 31, 37, 41, 53, 73)
    branch = {p: local(p) for p in primes}
    print("local identities at", len(primes), "primes and", 5*len(primes), "arguments")
    directions = [(a, b) for a in range(-3, 4) for b in range(1, 4)
                  if gcd(a, b) == 1] + [(1, 0)]
    count = 0
    for d in (73, 265, 73*265):
        assert d % 8 == 1 and legendre(d, 3) == legendre(d, 23) == 1
        for v in directions:
            for w in directions:
                m = incidence(v, w)
                if m:
                    ps = prime_divisors(abs(m)*d)-{2}
                    assert prod(odd_symbol(d, m, p) for p in ps) == 1
                    count += 1
    print("rational reciprocity tests", count)
    print("biquadratic ramification multiplier", -(branch[73]*branch[5]*branch[53])**2)


if __name__ == "__main__":
    main()
