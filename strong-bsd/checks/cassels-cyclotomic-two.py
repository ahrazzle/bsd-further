"""Check signatures, Frobenius orders and the local coordinate images modulo 4."""
from math import gcd


def rank(values):
    pivots = {}
    for v in values:
        while v:
            j = v.bit_length()
            if j not in pivots:
                pivots[j] = v
                break
            v ^= pivots[j]
    return len(pivots)


def check_signs(m):
    h, q = 3**m, 3**(m+1)
    residues = [min(x, q-x) for x in (pow(2, j, q) for j in range(h))]
    assert len(set(residues)) == h
    row = sum(1 << i for i, a in enumerate(residues) if 4*a > q)
    mask = (1 << h)-1
    assert rank(((row << i) | (row >> (h-i))) & mask for i in range(h)) == h
    for p, cap in ((2, 0), (5, 0), (7, 0), (17, 1), (15121, 2)):
        assert gcd(p, q) == 1
        order = 1
        while pow(p, order, q) not in (1, q-1):
            order *= 3
            assert order <= h
        assert h//order == 3**min(m, cap)
    print("layer", m, "signature rank", h)


def check_local(h, polynomial):
    # Work in (Z/4)[x]/polynomial with polynomial a monic binary lift.
    n = 1 << h
    unit = (1,)+(0,)*(h-1)

    def lift(i):
        return tuple((i >> k) & 1 for k in range(h))

    def add(a, b, k=1):
        return tuple((x+k*y) % 4 for x, y in zip(a, b))

    def mul(a, b):
        c = [0]*(2*h-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] += x*y
        for i in range(2*h-2, h-1, -1):
            for j in range(h):
                if polynomial & (1 << j):
                    c[i-h+j] -= c[i]
        return tuple(x % 4 for x in c[:h])

    def power(a, k):
        r = unit
        while k:
            if k & 1:
                r = mul(r, a)
            k >>= 1
            a = mul(a, a)
        return r

    teich = [power(lift(i), n) for i in range(n)]
    assert all(power(a, n-1) == unit for a in teich[1:])
    squares = {mul(a, a) for a in teich}
    for d in (1, -3, 15121, -45363):
        bvals = []
        for a in teich[2:]:
            inv = power(a, n-2)
            if d > 0:
                r = power(inv, n//2)
                b = add(r, power(r, 4))
                u, v = 10*d, 17*d
            else:
                b = power(add(a, unit), n-2)
                u, v = -7*d, -17*d
            x = mul(a, add(unit, b, 2))
            y2 = mul(mul(x, add(x, unit, -u)), add(x, unit, -v))
            assert y2 in squares
            bvals.append(sum((x % 2) << i for i, x in enumerate(b)))
        assert rank(bvals) == h-(d > 0)
        print("degree", h, "twist", d, "unit image span", rank(bvals))


if __name__ == "__main__":
    for m in range(8):
        check_signs(m)
    check_local(3, 0b1011)
    check_local(9, (1 << 9) | (1 << 4) | 1)
