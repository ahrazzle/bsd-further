#!/usr/bin/env python3
"""Finite incidence-character-square-field identities."""
from itertools import product
from math import comb


def kummer_check():
    # Square classes in the ordered basis -1, 2, 5, 7, 17.
    def bits(n):
        b = int(n < 0)
        n = abs(n)
        for j, p in enumerate((2, 5, 7, 17), 1):
            while n % p == 0:
                n //= p
                b ^= 1 << j
        assert n == 1
        return b

    basis = [(bits(a), bits(b)) for a, b in
             ((1, -1), (2, -2), (170, -10), (10, -70))]
    classes = {(0, 0)}
    for x, y in basis:
        classes |= {(a ^ x, b ^ y) for a, b in classes}
    assert len(classes) == 16
    for x, y in classes - {(0, 0)}:
        n = sum(not ((x & e).bit_count() % 2 or (y & e).bit_count() % 2)
                for e in range(32))
        assert n in (8, 16)


def truncation():
    count = 0
    for r in range(1, 41):
        for k in range(r):
            # Absolute sum of the coefficients of f(I) in the error at |D|=r.
            total = 1 + sum(comb(r, j)*comb(r-j-1, k-j) for j in range(k+1))
            assert total <= 2*3**(k+1)*comb(r, k+1)
            count += 1
    return count


def divisors():
    count = 0
    for w, u, v in product(range(5, 15), range(1, 12), range(1, 12)):
        # Alternating finite pairings require paired elementary divisors.
        old = sorted([u, u, v, v])
        new = [1]*(2*w-6-len(old)) + [e+1 for e in old]
        assert [e-1 for e in new if e > 1] == old
        assert sum(new)-sum(old) == 2*w-6 == len(new)
        for j in range(1, 14):
            assert (sum(min(j, e) for e in new)
                    - sum(min(j-1, e) for e in old) == len(new))
        count += 1
    return count


if __name__ == "__main__":
    kummer_check()
    print("15 Kummer classes, 32 sign patterns each")
    print(truncation(), "truncations and", divisors(), "module examples passed")
