#!/usr/bin/env python3
"""Exact low-level image and visibility tests, with a small prime check."""

from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt


def matmul(A, B):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))


def add(A, B, sign=1):
    return tuple(tuple(x + sign*y for x, y in zip(a, b)) for a, b in zip(A, B))


def parity(F):
    d = (F[0][0]*F[1][1]-F[0][1]*F[1][0]) % 8
    a, b = (d % 4 == 3), (d in (3, 5))
    return ((int(a), int(a ^ b)), (0, int(b)))


def translation_test():
    identity = ((1, 0), (0, 1))
    signs = [((-1, 0), (0, 1)), ((1, 0), (0, -1))]
    fives = [((5, 0), (0, 1)), ((1, 0), (0, 5))]
    translations = []
    for F, G in zip(signs, fives):
        assert matmul(F, G) == matmul(G, F)
        translations.append(add(matmul(add(identity, G, -1), parity(F)),
                                matmul(add(F, identity, -1), parity(G))))
    for F in (signs[1], ((-1, 0), (2, 1))):
        assert matmul(F, F) == identity
        translations.append(matmul(add(identity, F), parity(F)))
    span = {tuple(sum(bit*A[i][j] for bit, A in zip(bits, translations)) % 4
                  for i, j in product(range(2), repeat=2))
            for bits in product((0, 1), repeat=4)}
    assert span == set(product((0, 2), repeat=4))
    print("Full span of", len(span), "even translations modulo four")


def image(generators, q):
    group, todo = {(0, 0)}, [(0, 0)]
    while todo:
        x, y = todo.pop()
        for a, b in generators:
            v = ((x+a) % q, (y+b) % q)
            if v not in group:
                group.add(v)
                todo.append(v)
    return group


def matrix_test(q=8):
    def lifts(x, y):
        return list(product(range(x, q, 2), range(y, q, 2)))

    total = Q()
    for a, b, c in product(range(2), repeat=3):
        size, hit, residual = 0, 0, 0
        for h, u, v in product(lifts(a, c), lifts(a, 0), lifts(a ^ b, b)):
            r = a ^ b ^ ((h[0]//2) & 1)
            group = image((h, u, v), q)
            allowed = sum(y % 2 == r for x, y in group)
            I = gcd(q*q, *(q*z for C in (h, u, v) for z in C),
                    *(x*Y-y*X for (x, y), (X, Y) in ((h,u),(u,v),(v,h))))
            assert I*len(group) == q*q
            assert 2*allowed == len(group)*(1 if c or b else 2*(r == 0))
            if I >= q:
                residual += allowed
            size += q*q//2
            hit += allowed
        target = (Q(1) if a+b+c >= 2 else Q(3, 7) if a+b+c else Q(13, 70))
        assert Q(hit-residual, size) <= target <= Q(hit, size)
        total += target/32
        print(f"{a}{b}{c}: finite probability {Q(hit, size)}, "
              f"limiting target {target}")
    assert total == Q(383, 2240)


def add_mod(p, R, S):
    if R is None or S is None:
        return S if R is None else R
    x, y = R
    X, Y = S
    if x == X and (y + Y) % p == 0:
        return None
    a, b = ((3*x*x - 54*x + 170, 2*y) if x == X else (Y-y, X-x))
    slope = a * pow(b, -1, p) % p
    Z = (slope*slope + 27 - x - X) % p
    return Z, (slope*(x-Z) - y) % p


def subgroup(p, generators):
    result, todo = {None}, [None]
    while todo:
        R = todo.pop()
        for A in generators:
            P0 = add_mod(p, R, A)
            if P0 not in result:
                result.add(P0)
                todo.append(P0)
    return result


def mul_mod(p, k, A):
    R = None
    while k:
        if k & 1:
            R = add_mod(p, R, A)
        k //= 2
        A = add_mod(p, A, A)
    return R


def prime_data(p):
    if p in (2, 5, 7, 17) or any(p % n == 0 for n in range(2, isqrt(p)+1)):
        return None
    if any(pow(b, (p-1)//2, p) != 1 for b in (10, -7)):
        return None
    counts = [0]*p
    for y in range(p):
        counts[y*y % p] += 1
    N = 1+sum(counts[x*(x-10)*(x-17) % p] for x in range(p))
    odd = N//(N & -N)
    return (mul_mod(p, 2*odd, (1 % p, 12 % p)),
            mul_mod(p, 2*odd, (8 % p, 12 % p)), (10 % p, 0))


def primes():
    seen, missed = [], []
    for p in range(3, 5000, 2):
        data = prime_data(p)
        if data is None:
            continue
        U, V, S = data
        G = subgroup(p, [U, V])
        if p < 500:
            A, B = (1 % p, 12 % p), (8 % p, 12 % p)
            direct = subgroup(p, [add_mod(p, A, A), add_mod(p, B, B)])
            assert (S in G) == (S in direct)
        (seen if S in G else missed).append(p)
    assert 37 in seen and 191 in missed
    print("Split primes below 5000, visible", len(seen), "missed", len(missed))


if __name__ == "__main__":
    translation_test()
    matrix_test()
    primes()
