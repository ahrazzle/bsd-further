"""Small exact checks for projective-1088.md. Python 3.10+.

This is a formal cyclic model. It tests the real Gram, trace, index and
denominator calculations. It is not a computation of any CM points.
"""
from math import isqrt, prod


def valuation(x):
    assert x
    v = 0
    while x % 5 == 0:
        x //= 5
        v += 1
    return v


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def shift(x, k):
    j = k % len(x)
    return x[-j:]+x[:-j]


def vector_sum(*xs):
    return [sum(t) for t in zip(*xs, strict=True)]


def scale(c, x):
    return [c*t for t in x]


def det(a):
    # All matrices passed here are positive definite Gram matrices.
    a = [row[:] for row in a]
    prev = 1
    for i in range(len(a)-1):
        pivot = a[i][i]
        assert pivot > 0
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                z = a[j][k]*pivot-a[j][i]*a[i][k]
                assert z % prev == 0
                a[j][k] = z//prev
        prev = pivot
    return a[-1][-1]


def gram_det(vectors):
    return det([[dot(x, y) for x in vectors] for y in vectors])


def index(reg, sub):
    assert sub % reg == 0
    i = isqrt(sub//reg)
    assert i*i*reg == sub
    return i


def gaussian_mul(z, w):
    a, b = z
    x, y = w
    return a*x-b*y, a*y+b*x


def gaussian_pow(z, n):
    w = (1, 0)
    for _ in range(n):
        w = gaussian_mul(w, z)
    return w


def gaussian_sub(z, w):
    return z[0]-w[0], z[1]-w[1]


a = -4
alpha = (-2, 1)
bar = (-2, -1)
b = [1, a]
for n in range(2, 81):
    b.append(a*b[-1]-5*b[-2])
for n in range(1, 81):
    assert b[n] % 5
    assert n+sum((n-m)*(5**m-5**(m-1)) for m in range(1, n+1)) == (5**n-1)//4
    for u in ((5, 1), (0, 5), (7, -9)):
        prev = gaussian_mul(gaussian_pow(alpha, n-1), u)
        r0, rn = prev[1], gaussian_mul(alpha, prev)[1]
        assert gaussian_sub((rn, 0), gaussian_mul(bar, (r0, 0))) == prev
        # Membership in bar^n * Z[i] via multiplication by alpha^n.
        diff = gaussian_sub(gaussian_mul(alpha, (rn, 0)), gaussian_mul((b[n], 0), u))
        assert all(t % 5**n == 0 for t in gaussian_mul(gaussian_pow(alpha, n), diff))
        assert rn*rn <= 5**n*dot(u, u)
print("Gaussian lift criterion and determinant exponents checked through 80 layers")

# Two layers of a rational metric. Other invariant directions are orthogonal
# unit vectors and are omitted. M_2 has the standard regular basis enlarged
# by e = (1/5,...,1/5), whose fivefold multiple is the full orbit sum.
d = 25
e = [1]*d  # all ambient coordinates multiplied by five
B = [[5]*d, [5*int(i % 5 == 0) for i in range(d)], [5]+[0]*(d-1)]
Y = [B[0], scale(a, B[1])]
Y.append(vector_sum(scale(a*a, B[2]),
                    *[scale(-1, shift(B[2], i)) for i in range(5)]))
Z = [vector_sum(shift(y, 1), scale(-1, y)) for y in Y]
C = [[0]]
lattice = [e]
for n in (1, 2):
    h = 5**n
    step = h//5
    assert vector_sum(*[shift(Y[n], j*step) for j in range(5)]) == (
        scale(a, Y[0]) if n == 1 else vector_sum(scale(a, Y[1]), scale(-1, Y[0])))
    assert vector_sum(*[shift(Y[n], j) for j in range(h)]) == scale(b[n]*5, e)

    # W = Z - (bar/5) Z_old, so 5*C is integral.
    z, old = Z[n], Z[n-1]
    def entry(k):
        x, y = dot(z, shift(old, k)), dot(old, shift(z, k))
        assert x == y
        return 5*dot(z, shift(z, k))+dot(old, shift(old, k))-a*x

    w = [entry(i) for i in range(h)]
    assert sum(w) == 0
    assert [sum(w[j::step]) for j in range(step)] == C[-1]
    C.append(w)
    cofactor = det([[w[(j-i) % h] for j in range(h-1)] for i in range(h-1)])
    base = gram_det([e])
    lattice.extend(shift(z, i) for i in range(h-step))
    reg = gram_det([e]+[shift(B[n], i) for i in range(h-1)])
    sub = gram_det(lattice)
    assert sub*5**(h-1+(h-1)//4-n) == base*cofactor
    j = index(reg, sub)
    raw = index(reg, gram_det([e]+[shift(z, i) for i in range(h-1)]))
    assert valuation(j) == valuation(raw) == n
    assert raw == j*prod(abs(b[n-m])**(4*5**(m-1)) for m in range(1, n+1))
    print(f"cyclic model degree {h}, successive index {j}, highest index {raw}")
