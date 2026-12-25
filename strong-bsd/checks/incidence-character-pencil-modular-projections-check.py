#!/usr/bin/env python3
"""Finite calculations for mod-two projections of rational reduction kernels."""

from fractions import Fraction as Q
from itertools import product
from collections import Counter, defaultdict

bits = list(product(range(2), repeat=2))


def parity_means(q=16):
    groups = defaultdict(lambda: [0, 0, 0])
    for x, y, z, w in product(range(q), repeat=4):
        det = x*w-y*z
        D = (1+2*(x+w)+4*det) % 8
        b = int(D in (3, 5))
        A = x % 2, y % 2, z % 2, w % 2
        key = (A, b)
        g = groups[key]
        g[0] += 1
        if det % q:
            g[1] += q//(det & -det)
        else:
            g[2] += 1
    means = {}
    for (A, b), (cases, known, extra) in groups.items():
        x, y, z, w = A
        if (x*w+y*z) % 2:
            mean = Q(1)
        elif any(A):
            mean = Q(1, 3)
        else:
            mean = Q(1, 8) if b else Q(9, 56)
        assert Q(known, cases*q) <= mean <= Q(known+extra, cases*q)
        assert cases*32 == q**4
        means[A, b] = mean
    print("All", len(means), "conditional determinant bounds passed at modulus", q)
    return means


def value_table():
    means = parity_means()
    rates = {}
    for i, j in bits[1:]:
        row = []
        for r, s in bits:
            subtotal = Q()
            for ((x,y,z,w), b), mean in means.items():
                a = x ^ w
                Ht = (x*r ^ y*s, z*r ^ w*s)
                Le = (a*i ^ (a ^ b)*j, b*j)
                if Ht == Le:
                    subtotal += mean
            rates[i,j,r,s] = subtotal/32
            row.append(str(subtotal/32))
        print("Primitive parity", i, j, "densities", *row)
    maxima = Counter()
    for chi in list(product(range(2), repeat=4))[1:]:
        top = max(v for p, v in rates.items() if sum(i*j for i,j in zip(chi,p)) % 2)
        assert top > Q(7,64)
        maxima[top] += 1
    assert maxima == {Q(9,28):8, Q(513,1792):4, Q(289,1792):2, Q(643,5376):1}
    print("Character maxima", {str(k):v for k,v in maxima.items()})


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


def projection_check(primes):
    # Traverse the graph of the reduction homomorphism together with mod-two bits.
    Q0 = ((1,12),(8,12),(0,0),(10,0))
    moves = [tuple((x % p,y % p) for p in primes) for x,y in Q0]
    zero = tuple(None for p in primes)
    todo = [(zero, 0)]
    orbit = set(todo)
    while todo:
        v, bits0 = todo.pop()
        for j, A in enumerate(moves):
            B = tuple(add_mod(p,a,b) for p,a,b in zip(primes,v,A))
            u = (B, bits0 ^ (1 << j))
            if u not in orbit:
                orbit.add(u)
                todo.append(u)
    kernel = [bits0 for v, bits0 in orbit if v == zero]
    classes = defaultdict(list)
    for v, b in orbit:
        classes[v].append(b)
    for chi in range(16):
        def sign(x):
            return (-1)**((chi & x).bit_count())
        zero_mode = int(all(sign(x)==1 for x in kernel))
        for C in classes.values():
            assert sum(sign(x) for x in C)**2 == zero_mode*len(C)**2
    print("Primes", primes, "rational classes", len(classes), "kernel bits", sorted(kernel))


if __name__ == "__main__":
    value_table()
    for P in [(3,), (11,), (3,11), (11,13), (3,11,13), (37,43)]:
        projection_check(P)
