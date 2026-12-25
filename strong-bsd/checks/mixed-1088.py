"""Finite local mixed-height computations for the conductor 1088 curve."""
from math import isqrt


def isprime(q):
    return all(q%d for d in range(2, isqrt(q)+1))


def mixed(q, root):
    assert isprime(q) and q % 5 == 1 and (root*root+151) % q == 0
    n = (q-1)//5
    # Class relations for the two split places above 2, 5 and 17.
    for a in [3, 11, 19]:
        assert pow((a+root)*pow(a-root, -1, q), n, q) == 1
    F = [0]*q
    for i in range(q):
        F[i*i % q] += 1
    order = 1+sum(F[(x*x*x+x*x-25*x+39) % q] for x in range(q))
    if order % 5 == 0:
        return order, None
    generator = next(y for i in range(2, q) if (y:=pow(i, n, q)) != 1)
    powers = [pow(generator, i, q) for i in range(5)]
    S = (3, 0)

    def slope_step(a, b, support):
        # Return (a+b,g_{a,b}(support)), for divisor (U)-(S).
        if a is None:
            return b, 1
        if b is None:
            return a, 1
        x1, y1 = a
        x2, y2 = b
        if x1 == x2 and (y1+y2) % q == 0:
            c = None
            def value(R):
                return (R[0]-x1) % q
        else:
            if x1 == x2:
                m = (3*x1*x1+2*x1-25)*pow(2*y1, -1, q) % q
            else:
                m = (y2-y1)*pow(x2-x1, -1, q) % q
            x3 = (m*m-1-x1-x2) % q
            y3 = (m*(x1-x3)-y1) % q
            c = x3, y3
            def value(R):
                return (R[1]-y1-m*(R[0]-x1))*pow(R[0]-x3, -1, q) % q
        left = value(support)
        right = value(S)
        assert left*right % q != 0
        return c, left*pow(right, -1, q) % q

    def add(a, b):
        if a is None or b is None:
            return b if a is None else a
        x, y = a
        u, v = b
        if x == u and (y+v) % q == 0:
            return None
        num, den = (3*x*x+2*x-25, 2*y) if x == u else (v-y, u-x)
        slope = num*pow(den, -1, q)
        w = (slope*slope-1-x-u) % q
        return w, (slope*(x-w)-y) % q

    def multiply(n, a):
        if n == 0:
            return None
        y = multiply(n//2, add(a, a))
        return add(y, a) if n % 2 else y

    def evaluation(n, R, first, support):
        a, z = None, 1
        for bit in bin(n)[2:]:
            a, u = slope_step(a, a, support)
            z = z*z*u % q
            if bit == "1":
                a, u = slope_step(a, R, support)
                z = z*first*u % q
        assert a == multiply(n, R)
        return z

    def torus(r, column):
        R = (-303*pow(49, -1, q) % q, 60*r*pow(343, -1, q) % q)
        assert (R[1]**2-R[0]**3-R[0]**2+25*R[0]-39) % q == 0
        P = [(q-1, 8), (7, 16)][column]
        # S-P=(1,4), S-Q=(5,8).
        support = [(1, 4), (5, 8)][column]
        assert add(S, (P[0], -P[1])) == support
        beta = [5+r, 55-3*r][column]*pow(2, -1, q) % q
        first = 3*pow(beta, -1, q) % q
        z = evaluation(order, R, first, support)
        assert multiply(order, R) is None
        bit = powers.index(pow(z, n, q))*pow(order, -1, 5) % 5
        # Fifth root in the column and then independently in the row.
        D = multiply(pow(5, -1, order), R)
        assert multiply(5, D) == R
        den = evaluation(5, D, 1, support)
        colbit = powers.index(pow(first*pow(den, -1, q), n, q))
        A = multiply(pow(5, -1, order), P)
        assert multiply(5, A) == P
        den2 = evaluation(5, A, 1, add(S, (R[0], -R[1])))
        rowbit = powers.index(pow(first*pow(den2, -1, q), n, q))
        assert colbit == bit == rowbit, (bit, colbit, rowbit)
        return z, bit
    entries = [[torus(r, i) for r in (root, q-root)] for i in range(2)]
    return order, (generator, entries, [(a[1]-b[1]) % 5 for a, b in entries])


if __name__ == "__main__":
    # Norms of the two corrections, with the odd prime orientations.
    assert (5**2+151)//4 == 4*11
    assert (55**2+9*151)//4 == 8*137
    for p, s, value in [(11, 6, 4), (137, 64, 8)]:
        assert (s*s+151) % p == 0
        assert 60*s*pow(343, -1, p) % p == value
    assert (5+6) % 11 == (55-3*64) % 137 == 0
    # Each tuple contains the place, the rational point count, and the
    # two torus orders evaluated modulo fifth powers by the same generator.
    data = [
        (24391, 4464, 24592, [4, 2]),
        (34651, 9242, 34638, [2, 4]),
        (79531, 34198, 79394, [0, 2]),
        (104761, 22499, 104724, [4, 0]),
        (108571, 47567, 108772, [4, 1]),
    ]
    for q, r, h, vector in data:
        card, (root, table, bits) = mixed(q, r)
        assert (card, bits) == (h, vector)
        rational_direction = bits[1], -bits[0] % 5
        log = (4*rational_direction[0]+2*rational_direction[1]) % 5
        print(q, r, card, root, table, bits, rational_direction, log)
