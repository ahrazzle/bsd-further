"""Elementary checks for the three labeled Frobenius slots."""
from itertools import product
from math import isqrt

q, r = 3191, 1473
assert all(q % d for d in range(2, isqrt(q)+1))
assert (r*r+151) % q == 0

def rhs(x):
    return (x**3+x*x-25*x+39) % q


def add(a, b):
    if a is None or b is None:
        return b if a is None else a
    x, y = a
    u, v = b
    if x == u and (y+v) % q == 0:
        return None
    if x == u:
        m = (3*x*x+2*x-25)*pow(2*y, -1, q)
    else:
        m = (v-y)*pow(u-x, -1, q)
    z = (m*m-1-x-u) % q
    return z, (m*(x-z)-y) % q


def multiple(n, a):
    if n == 0:
        return None
    b = multiple(n//2, add(a, a))
    return add(b, a) if n % 2 else b


def residue(x, y):
    assert (y*y-rhs(x)) % q == 0
    return multiple(128, (x % q, y % q))


counts = [0]*q
for a in range(q):
    counts[a*a % q] += 1
assert 1 + sum(counts[rhs(a)] for a in range(q)) == 3200
P = residue(-1, 8)
Q = residue(7, 16)
R = residue(-303*pow(49, -1, q), 60*r*pow(343, -1, q))
for point in (P, Q, R):
    assert point is not None and multiple(5, point) is None
assert P[0] not in (R[0], multiple(2, R)[0])
assert Q == add(multiple(4, P), multiple(2, R))
print("Independent reductions and relation", P, Q, R)

def mul(a, b):
    x, y, z, w = a
    s, t, u, v = b
    return ((x*s+y*u) % 5, (x*t+y*v) % 5,
            (z*s+w*u) % 5, (z*t+w*v) % 5)


def iterate(a, n):
    y = (1, 0, 0, 1)
    for _ in range(n):
        y = mul(y, a)
    return y


count = 0
for x, y, z, w in product(range(5), repeat=4):
    d = (x*w-y*z) % 5
    t = (x+w) % 5
    if not d:
        continue
    a = (x, y, z, w)
    b = tuple(e*pow(d, -1, 5) % 5 for e in (w, -y, -z, x))
    assert tuple((e+d*f) % 5 for e, f in zip(a, b)) == (t, 0, 0, t)
    if d == 1 and t == 3:
        assert iterate(a, 5) == (4, 0, 0, 4)
    count += 1
print("Invertible matrix identities", count)
for p, expected in [(3, -2), (7, -4)]:
    a = -sum(0 if (v := x**3+x*x-25*x+39) % p == 0
             else 1 if pow(v, (p-1)//2, p) == 1 else -1 for x in range(p))
    assert a == expected and a % 2 == 0
    assert [n for n in range(-6, 7) if n*n <= 4*p and n % 2 == 0
            and (n-expected) % 5 == 0] == [expected]
    print("Expected residue from independent point count", p, a % 5)
