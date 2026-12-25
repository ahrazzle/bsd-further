"""Exact local Fourier and scalar checks for circle-intercept.md."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


density = run_path(str(Path(__file__).with_name("circle-density.py")))
delta = density["discriminant"]
order = density["order_data"]
local = density["c_local"]


def coefficient(curve, p, k, a, b):
    return local(p, k, *order(delta(curve, a, b), p))


def chart(p, modulus):
    for a in range(modulus):
        yield a, 1
    for b in range(0, modulus, p):
        yield 1, b


def transform(curve, p, k, x, y, bound):
    """Sum all unit multiples first, then sum the valuations of the vectors."""
    m = p**k
    prim = [0]*(bound+1)
    full = [coefficient(curve, p, k, 0, 0)]*(bound+1)
    for h in range(k):
        q = p**(k-h)
        scale = p**h
        bucket = [0]*(k-h+1)
        for a, b in chart(p, q):
            d = a*y-b*x
            j = 0
            while j < k-h and d % p == 0:
                j += 1
                d //= p
            bucket[j] += coefficient(curve, p, k, scale*a, scale*b)
        for i in range(bound+1):
            value = 0
            for j, count in enumerate(bucket):
                value += count*(q*(i+j >= k-h) - (q//p)*(i+j >= k-h-1))
            full[i] += value
            if h == 0:
                prim[i] += value
    return [F(x, m) for x in prim], [F(x, m) for x in full]


def check(curve, p, depth, u):
    x, y = u
    high = depth+2
    A = [[F(1)] for _ in range(high+1)]
    W = [[F(1)] for _ in range(high+1)]
    scalar = [F(1)]
    primitive = [F(1)]
    ap = -sum(coefficient(curve, p, 1, a, b) for a, b in chart(p, p))
    good = curve % p != 0
    for k in range(1, depth+1):
        prim, full = transform(curve, p, k, x, y, high)
        for i in range(high+1):
            A[i].append(prim[i])
            W[i].append(full[i])
            expected = prim[i]
            if k == 2 and i >= 1:
                expected += p
            if k >= 4 and i >= 3:
                expected += p**4*W[i-3][k-4]
            assert full[i] == expected, (curve, p, k, i, "full transform")
            if good and p != 2:
                if i == 0:
                    predicted = coefficient(curve, p, k, x, y)
                    if k == 1:
                        predicted += F(ap, p)
                    else:
                        predicted -= coefficient(curve, p, k-2, x, y)
                else:
                    predicted = -F((p-1)*ap, p) if k == 1 else -int(k == 2)
                    if i >= 2 and k >= 2:
                        predicted += p*p*A[i-2][k-2]
                assert prim[i] == predicted, (curve, p, k, i, "primitive transform")
        scalar.append(full[high]/p**k)
        primitive.append(prim[high]/p**k)
        predicted = primitive[k]+(F(1, p) if k == 2 else 0)
        if k >= 4:
            predicted += scalar[k-4]
        assert scalar[k] == predicted
    # At depth >= 2, the last two primitive averages equal the stabilized
    # local numerator once the singular fibers have been resolved.
    if depth >= 2:
        cp = 4 if (curve, p) == (1088, 2) else 1
        inv = 1-F(ap, p)+F(int(good), p)
        stabilized = (1-F(1, p))*cp*inv
        assert primitive[-1]+primitive[-2] == stabilized, (curve, p, "scalar")
    print("curve, prime, depth, dual slope, verified indices", curve, p, depth, u, high+1)


def check_ray(p, ap):
    r = F(1, p)
    a0 = 1+r+ap*r*r
    b = (1-r)*(1+r-ap*r)
    a, w = [], []
    for i in range(13):
        a.append(a0 if i == 0 else b+(a[i-2] if i >= 2 else 0))
        w.append(a[i]+(r if i else 0)+(w[i-3] if i >= 3 else 0))
    product = w[:]
    for shift in (1, 2, 3):
        product = [v-(product[i-shift] if i >= shift else 0)
                   for i, v in enumerate(product)]
    assert product == [a0, -ap*r-r*r, 0, -r]+[0]*9
    assert (1-r)*sum(product) == (1-r)**2*(1+r-ap*r)


if __name__ == "__main__":
    for label in (389, 1088):
        for prime, depth in ((2, 12), (3, 7), (5, 5), (7, 4), (17, 2), (389, 2)):
            directions = ((0, 1), (1, 0), (3, 1)) if prime < 389 else ((0, 1),)
            for direction in directions:
                check(label, prime, depth, direction)
            if prime > 2 and label % prime:
                trace = -sum(coefficient(label, prime, 1, a, b)
                             for a, b in chart(prime, prime))
                check_ray(prime, trace)
    print("All exact Fourier, stabilized scalar, and split ray checks passed.")
