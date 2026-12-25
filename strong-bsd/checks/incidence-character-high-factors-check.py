#!/usr/bin/env python3
"""Exact tests for the high prime factor comparison."""
from fractions import Fraction as Fr
from itertools import product
from math import gcd, lcm


def cubic(x, y, z):
    return x*(x-10*z)*(x-17*z)-y*y*z


def cutoff_check():
    primes = [p for p in range(2, 64) if all(p % i for i in range(2, p))]
    ns = {abs(cubic(*v)) for v in product(range(-8, 9), repeat=3)} - {0}
    count = 0
    for P in (1, 2, 3, 4, 5, 8, 9, 16, 25, 27, 32, 47, 49, 63):
        D = lcm(*range(1, P+1))
        for n in ns:
            removed = 1
            for p in primes:
                q = p
                while q <= P and n % q == 0:
                    removed *= p
                    q *= p
            assert n//gcd(n, D) == n//removed
            count += 1
    return count


def root_check():
    # x=1 has the two points (1,+/-12) colliding at 2,3.
    # The tangent of (1,12) is 119x-24y+169z=0.
    count = 0
    for p, n in ((2, 6), (3, 4), (5, 2), (7, 2), (11, 2)):
        lines = [((0, 0, 1), (3,)), ((119, -24, 169), (2, 1))]
        if p not in (2, 3):
            lines.append(((1, 0, -1), (1, 1, 1)))
        for k in range(2, n+1):
            q = p**k
            sums = [0]*len(lines)
            for x, y, z in product(range(q), repeat=3):
                if cubic(x, y, z) % q:
                    continue
                for j, ((a, b, c), _) in enumerate(lines):
                    t = a*x+b*y+c*z
                    sums[j] += q*int(t % q == 0)-(q//p)*int(t % (q//p) == 0)
            for j, (line, mult) in enumerate(lines):
                # Only the roots of the chosen lines need smooth reduction.
                # Check the predicted difference directly.
                H = lambda h: sum(p**(h-(h+a-1)//a) for a in mult)
                lhs = Fr(sums[j], q*(q-q//p))
                assert lhs == H(k)-H(k-1), (p, k, line, lhs, H(k)-H(k-1))
                count += 1
    return count


def exponent_check():
    for k in range(4, 301):
        assert Fr(1+k//2, k) <= Fr(3, 4)
        assert Fr(1+2*k//3, k) <= Fr(5, 6)
        if k % 3:
            assert Fr(1+2*k//3, k) <= Fr(4, 5)
    assert -1+Fr(1, 2) == -Fr(1, 2)
    assert -1+Fr(1, 2)+Fr(1, 3) == -Fr(1, 6)
    for i in range(1, 200):
        d = Fr(i, 1000)
        b = 1+d
        powers = [Fr(3, 2)*b, 2*b-1, 4*b-3, Fr(3, 2)+b/6, Fr(9, 5),
                  Fr(7, 4), 2-b/6]
        assert max(powers) < 2-d
        if i <= 166:
            assert Fr(11, 6) < 2-d


if __name__ == "__main__":
    print(cutoff_check(), "least common multiple identities")
    print(root_check(), "prime-power Fourier checks")
    exponent_check()
    print("297 higher powers and 199 threshold samples")
