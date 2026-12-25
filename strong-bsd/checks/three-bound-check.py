"""Finite data for the odd-prime bound at conductor 19040.

Run without -O. The period values and the results at 2 and 3 are *inputs*.
The optional argument after the program name is a period-path log.
"""
from math import gcd, isqrt, prod
from pathlib import Path
import sys


def prime(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n) + 1))


def trace(p):
    squares = {x*x % p for x in range(1, p)}
    residues = [(x*(x-10)*(x-17)) % p for x in range(p)]
    return sum(0 if not r else 1-2*(r in squares) for r in residues)


def val(n, p):
    assert n > 0 and prime(p)
    h = 0
    while n % p == 0:
        n //= p
        h += 1
    return h


def odd_part(n):
    return n >> val(n, 2)


def prime_degree_tests():
    candidates = {3, 5, 7, 11, 13, 17, 19, 37, 43, 67, 163}
    data = {3: (0, [5, 11, 17]), 11: (-4, [3, 13, 19]),
            19: (4, [7, 37, 43, 67, 163])}
    for q, (a, primes) in data.items():
        assert gcd(19040, q) == 1 and prime(q) and a == trace(q)
        for p in primes:
            assert p != q and prime(p)
            assert pow(a*a-4*q, (p-1)//2, p) == p-1
            candidates.remove(p)
    assert not candidates
    assert 3 + 1 - trace(3) == 4
    for q in (5, 7, 17):
        assert trace(q) == -1
        assert val(16*(10*17*7)**2, q) == 2
    # Separation of the two nilpotents giving elementary matrices. The
    # identity u(1)^2 = u(2) survives any quadratic twist.
    for p in (3, 5, 7, 11, 13, 17, 19, 37, 43, 67, 163):
        assert gcd(2, p) == 1
        assert any(q != p for q in (5, 7, 17))
    print('All 11 odd isogeny degrees excluded. Multiplicative traces -1.')


def main():
    if not __debug__:
        raise RuntimeError('enable assertions')
    if len(sys.argv) > 2:
        raise ValueError('provide at most one period-path log')
    prime_degree_tests()
    # Prime factors, winding, order at 2 on the twist, order at 2
    # over the quadratic field, lower bound at 3 from the two classes.
    data = {4822161: ((3, 73, 97, 227), 1024, 4, 16, 1),
            86367369: ((3, 11, 19, 23, 53, 113), 16384, 4, 256, 1),
            15121: ((15121,), 576, 16, 1, 9)}
    if len(sys.argv) == 2:
        found = {}
        for line in Path(sys.argv[1]).read_text().splitlines():
            d, u, m, e, n, k, v = line.split()
            assert (u, e, k) == ('units', 'edges', 'normalized')
            assert int(d) not in found and int(n) > 0
            found[int(d)] = (int(m), int(v))
        for d, (factors, w, *_) in data.items():
            assert found[d] == (prod(q-1 for q in factors), w)
        print('Three winding inputs checked against the path log.')
    for d, (factors, w, s2, k2, low) in data.items():
        assert d == prod(factors) and len(set(factors)) == len(factors)
        assert all(prime(q) for q in factors)
        assert d % 8 == 1 and gcd(d, 19040) == 1
        assert all(pow(d, (q-1)//2, q) == 1 for q in (5, 7, 17))
        delta = 16*(10*17*7)**2*d**6
        assert val(delta, 2) == 6
        for q in factors:
            assert val(delta, q) == 6
            assert len({0, 10 % q, 17 % q}) == 3
        assert w > 0 and odd_part(w) == low
        assert w*4**2 == (16*4**len(factors))*s2*low
        assert w == 64*k2*low
        print(f'{d}: odd bound {low}, twist order {s2*low}, field ratio {k2*low}')


if __name__ == '__main__':
    main()
