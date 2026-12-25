#!/usr/bin/env python3
"""Exact projective disk masses, potentials and the Kummer multiplicities."""
from fractions import Fraction as F
from itertools import product


def quartic(x, y):
    return x*y*(x-10*y)*(x-17*y)


def char(x, p):
    return 1 if pow(x, (p-1)//2, p) == 1 else -1


def valuation(v, p, j):
    for i in range(j):
        if v % p:
            return i, v
        v //= p
    return j, 0


def disk(p, j, k, unit):
    if k == j:
        return F(1, 2*p**((j+1)//2))
    if k % 2 or char(unit, p) == -1:
        return F(0)
    return F(1, p**(j-k//2))


def directions(p, j):
    for i in range(p**j):
        yield i, 1
    for i in range(0, p**j, p):
        yield 1, i


def local(p, J=4):
    assert not J % 2
    l = F(1, p)
    mass = []
    a = -sum(char(v, p) for x in range(p) if (v := quartic(x, 1)) % p)
    n = p+1-a
    for j in range(1, J+1):
        disks = {}
        for x, y in directions(p, j):
            k, u = valuation(quartic(x, y), p, j)
            disks[x, y] = disk(p, j, k, u)
        assert sum(disks.values()) == F(n, 2*p)
        mass.append(disks)

    count = 0
    branches = 0
    for x, y in directions(p, J):
        k, unit = valuation(quartic(x, y), p, J)
        T = sum(q[x % (p**j), y % (p**j)] for j, q in enumerate(mass, 1))
        # Last disk over each branch uses the actual branch point as test lift.
        if k == J:
            branches += 1
            T += l**(J//2+1)/(1-l)
            chi = 1
        else:
            chi = 0 if k % 2 else char(unit, p)
            if chi == 1:
                T += F(1, (p-1)*p**(J-k//2))
        phi = (1+l)*(1-(1-chi)*l**(k//2+1)/(1-chi*l))
        assert phi == (1-l)*(1+2*T)
        if chi == 1:
            assert (p-1)*T == 1
        count += 1
    assert branches == 4
    U = F(p*(p+1), (p-1)*n)
    assert U == (p+1)*F(p, n*(p-1))
    # The energy is a sum over projective disks. Beyond depth J the
    # nonbranch disks split uniformly and the branch tails start afresh.
    tail = F(0)
    for (x, y), val in mass[-1].items():
        k, unit = valuation(quartic(x, y), p, J)
        if k != J:
            tail += val**2/(p-1)
        else:
            # Rescale the branch disk by p^J. Its future energy equals
            # its square mass times the energy of the normalized split
            # square distribution on Z_p with density |x|_p^(-1/2).
            # P(v_p(x)=2j)= (1-l)*l^j, j>=0, two independent samples.
            # Common prefix from valuations and from equal square units.
            vmin = 2*l*l/(1-l*l)
            vsame = (1-l)**2/(1-l*l)
            unit_energy = F(2*p, (p-1)**2)
            tail += val**2*(vmin+vsame*unit_energy)
    energy = (sum(v*v for q in mass for v in q.values())+tail)*F(2*p, n)**2
    assert energy == 2*U/(p+1)
    print(f"p={p}, #E={n}, {count} potentials, minimum={energy}")

    for u in (F(0), F(1, p), F(1, 2), F(7, 8)):
        M = 1-F(1, n)+F(p-1, n)*u/(1-u)
        P = 1-F(a, p)+l
        A = (1-F(a, p)+(F(a, p)-l)*u)/((1-l)*P)
        assert M*(1-u)/(1-l) == A
        assert A*P == (1-F(a, p)+(F(a, p)-l)*u)/(1-l)
        if u == l:
            assert M == A == 1
    assert (1-F(a, p)+(F(a, p)-l))/(1-l) == 1
    return count


def kummer(a, b, m):
    group = list(product(range(a), range(b)))

    def add(P, Q, k=1):
        return (P[0]+k*Q[0]) % a, (P[1]+k*Q[1]) % b

    O = (0, 0)
    multiples = {add(O, P, m) for P in group}
    ker = sum(add(O, P, m) == O for P in group)
    labels = []
    seen = set()
    for P in group:
        if P not in seen:
            labels.append(P)
            seen.update(add(P, Q) for Q in multiples)
    assert len(labels) == ker
    f = {P: 1+((P[0]+2*P[1])**2+P[1]) % 11 for P in group}
    totals = 0
    counts = {}
    for D in labels:
        for P, Q in product(group, repeat=2):
            U = add(P, Q, -1)
            V = add(add(U, Q, m), D)
            counts[U, V] = counts.get((U, V), 0)+1
            totals += f[U]*f[V]
    assert len(counts) == len(group)**2 and set(counts.values()) == {ker}
    assert totals == ker*sum(f.values())**2
    return len(counts)*ker


if __name__ == "__main__":
    tested = sum(local(p) for p in (3, 11, 13))
    print(f"projective directions {tested}")
    count = sum(kummer(a, b, m) for a, b in ((2, 2), (4, 6), (8, 3), (9, 5))
                for m in (2, 3, 4, 5, 6, 12))
    print(f"ordered triples in the finite Kummer sums {count}")
