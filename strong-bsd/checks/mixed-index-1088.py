"""Exact finite models for mixed-index-1088.md and signed-index-1088.md.

Python 3.10+, standard library. The point model is a rational regular
representation. No CM points or arithmetic Selmer groups are computed.
"""
from math import prod


def v5(x):
    assert x
    n = 0
    while x % 5 == 0:
        n += 1
        x //= 5
    return n


def det_abs(m):
    a = [row[:] for row in m]
    assert all(len(row) == len(a) for row in a)
    prev = 1
    for i in range(len(a)-1):
        if not a[i][i]:
            j = next(j for j in range(i+1, len(a)) if a[j][i])
            a[i], a[j] = a[j], a[i]
        pivot = a[i][i]
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                x = a[j][k]*pivot-a[j][i]*a[i][k]
                assert x % prev == 0
                a[j][k] = x//prev
        prev = pivot
    return abs(a[-1][-1])


def orbit(x, gamma, beta):
    d = len(x)//5
    return [x[5*((i-gamma) % d)+(j-beta) % 5] for i in range(d) for j in range(5)]


def trace_step(x):
    k = len(x)//5
    return [sum(x[j::k]) for j in range(k)]


def add(*xs):
    return list(map(sum, zip(*xs, strict=True)))


def mul(n, x):
    return [n*t for t in x]


def orb_det(x):
    d = len(x)//5
    return det_abs([orbit(x, i, j)[:-1] for i in range(d) for j in range(5)][:-1])


a = -4
b = [1, a]
u = [-6, 20]
for n in range(2, 61):
    b.append(a*b[-1]-5*b[-2])
    u.append(a*u[-1]-5*u[-2])
for n in range(61):
    assert v5(u[n]) == min(n, 2) and v5(b[n]) == 0
    assert n+sum((n-m)*4*5**(m-1) for m in range(1, n+1)) == (5**n-1)//4
print("Hecke recurrences and determinant exponents checked through 60 levels")

Y = [-1, 1, 0, 0, 0]
Z = [mul(-6, Y)]
Z.append(add(mul(20, Y+[0]*20), [-1]+[0]*4+[1]+[0]*19))
Z.append(add(mul(a, Z[1]), mul(-1, Z[0]*5))+[0]*100)
assert trace_step(Z[1]) == mul(20, Y)
assert trace_step(Z[2]) == add(mul(a, Z[1]), mul(-1, Z[0]*5))

for n in (1, 2):
    d = 5**n
    D = 5*d
    # ell = gamma - beta^3 - (beta-1)^2 and h(zeta) = zeta^3 + pi^2.
    unit = [1]+[0]*(D-1)
    ell = add(orbit(unit, 1, 0), mul(-1, orbit(unit, 0, 3)),
              mul(-1, orbit(unit, 0, 2)), mul(2, orbit(unit, 0, 1)), mul(-1, unit))
    assert sum(ell) == 0
    strict = v5(orb_det(ell))
    assert strict == 4*n+1

    # In the augmentation lattice delete one coordinate. For the old
    # step retain four translates. Each new step retains four entries
    # out of every block of five conjugates.
    all_orbits = [orbit(Y*d, 0, j)[:-1] for j in range(4)]
    for m in range(1, n+1):
        z = Z[m]*(d//5**m)
        assert not sum(z)
        all_orbits.extend(orbit(z, i, j)[:-1]
                          for i in range(4*5**(m-1)) for j in range(5))
    successive = det_abs(all_orbits)
    raw = orb_det(Z[n])
    ratio = abs(u[n])**4*prod(abs(b[n-m])**(4*5**m) for m in range(1, n+1))
    assert successive and raw == ratio*successive
    assert v5(raw)-v5(successive) == 4*min(n, 2)

    # The intersection of horizontal and pure supports is controlled
    # integrally by row and column differences.
    cross = add(unit, mul(-1, orbit(unit, 1, 0)), mul(-1, orbit(unit, 0, 1)),
                orbit(unit, 1, 1))
    keep = [5*i+j for i in range(1, d) for j in range(1, 5)]
    assert det_abs([[row[pos] for pos in keep] for row in
                    (orbit(cross, *divmod(k, 5)) for k in keep)]) == 1

    # First moments on every cyclic graph, with the genuine image fixed.
    moments = []
    for l in range(0, d, d//5):
        trace = add(*(orbit(Z[n], -l*j, j) for j in range(5)))
        moments.append([t % d for t in add(*(mul(i, orbit(trace, i, 0))
                                              for i in range(d)))])
    assert all(y == moments[0] for y in moments)

    # Simulate beta/5 = (-2,-1,0), X_B=(1,0,0), X_-=(0,0,1).
    norms = {((-50*i+d*j) % D, (-25*i) % D, (d*k) % D)
             for i in range(d//5) for j in range(5) for k in range(5)}
    assert len(norms) == D
    assert sum(z == 0 for x, y, z in norms) == d
    assert sum(x == y == 0 for x, y, z in norms) == 5
    print(f"degree {D}, strict torsion length per copy {strict}, orbit ratio {ratio}")
