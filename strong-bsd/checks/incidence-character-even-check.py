"""Checks for incidence-character-even.md. Run with Python 3."""
from fractions import Fraction
from itertools import product
from math import isqrt, prod

S = (2, 3, 5, 7, 17)
M = 32*3*5*7*17
basis = (-1, 2, 5, 7, 17)


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def bit(n, p):
    v = pow(n, (p-1)//2, p)
    assert v
    return int(v != 1)


def loc(n, p):
    j = 0
    while n % p == 0:
        n //= p
        j ^= 1
    if p == 2:
        k = n % 8
        return j + 2*(k in (3, 7)) + 4*(k in (3, 5))
    return j + 2*bit(n, p)


def span(gens):
    elements = {0}
    for c in gens:
        elements |= {i ^ c for i in elements}
    return elements


def pivots(rows):
    piv = {}
    for row in rows:
        while row and row.bit_length() in piv:
            row ^= piv[row.bit_length()]
        if row:
            piv[row.bit_length()] = row
    return piv


def annihilator(cols, gens, e):
    sub = span(gens)
    assert len(sub) == 1 << e
    return [sum(((j & c).bit_count() % 2) << i for i, c in enumerate(cols))
            for j in range(1 << (2*e))
            if not any((j & g).bit_count() % 2 for g in sub)]


def actual(p, ps):
    d = prod(ps)
    e = 3 if p == 2 else 2
    gens = [(170, -10*d), (10*d, -70)]
    if p == 2:
        gens.append((2, -2))
    if p == 7:
        gens.append((1, -1))
    cols = [loc(a, p) << j for j in (0, e) for a in basis+ps]
    return annihilator(cols, [loc(a, p) + (loc(b, p) << e) for a, b in gens], e)


def symbols(ps, b):
    mat = [[0]*4 for _ in range(4)]
    for i, j in ((1, 0), (2, 0), (3, 0), (2, 1), (3, 1), (3, 2)):
        if j == 0:
            mat[i][j] = b
        else:
            c = {(2, 1): -10, (3, 1): -17, (3, 2): -7}[i, j]
            mat[i][j] = bit(c, ps[j]) ^ mat[0][j]
        mat[j][i] = mat[i][j] ^ int(ps[i] % 4 == ps[j] % 4 == 3)
    return mat


def symbolic(ps, b):
    rows = [1]  # real sign in first coordinate
    ranks = [1]
    for p in basis[1:]:
        rows += actual(p, ps)
        ranks.append(len(pivots(rows)))
    mat = symbols(ps, b)
    for k, p in enumerate(ps):
        un = sum(mat[j][k] for j in range(4)) % 2
        x, y = bit(170, p), bit(-10, p) ^ un
        z, w = bit(10, p) ^ un, bit(-70, p)
        uk = sum(bit(c, p) << i for i, c in enumerate(basis))
        uk += sum(mat[j][k] << (j+5) for j in range(4))
        v = 1 << (k+5)
        new = [uk ^ ((v*x) << 9) ^ (v*z),
               (uk << 9) ^ ((v*y) << 9) ^ (v*w)]
        if b == bit(ps[1], ps[0]):
            assert span(new) == span(actual(p, ps))
        rows += new
        ranks.append(len(pivots(rows)))
    assert ranks == [1, 4, 6, 8, 9, 11, 13, 14, 14]
    assert sorted(pivots(rows)) == [i for i in range(1, 19) if i not in (2, 3, 5, 8)]
    certificate = [0x00001, 0x00189, 0x00402, 0x24924, 0x00804,
                   0x0341e, 0x00008, 0x01195, 0x3d810]
    certificate += ([0x00032, 0x06420, 0x08150, 0x2a000, 0x22280],
                    [0x001d2, 0x3a420, 0x080b0, 0x16000, 0x1e280])[b]
    assert set(certificate) <= set(rows) and len(pivots(certificate)) == 14
    # Columns for T1, T2 the new point, and the old class (5,35).
    classes = [0b000010110 + (0b111100111 << 9),
               0b111100110 + (0b000001111 << 9),
               0b110000000 + (0b101000000 << 9),
               0b000000100 + (0b000001100 << 9)]
    assert len(span(classes)) == 16
    assert not any((c & r).bit_count() % 2 for c in classes for r in rows)
    return rows


def forms(u, v):
    return (u, v, 9*v-10*u, (9*v-17*u)//4)


def psi(x):
    return 3*x**4 - 108*x**3 + 1020*x**2 - 28900


def examples():
    assert psi(17) == -119**2 and psi(20) < 0 < psi(21)
    sample = forms(29, 4561)
    assert all(map(prime, sample))
    for b, u, v in ((0, 571229, 1775281), (1, 1028189, 3888721)):
        assert (u % M, v % M) == (29, 4561)
        assert 21*u < 9*v < 46*u
        ps = forms(u, v)
        assert len(set(ps)) == 4 and all(map(prime, ps))
        d = prod(ps)
        assert d % 8 == 1 and not any(bit(d, p) for p in (5, 7, 17))
        assert [z % 8 for z in ps] == [5, 1, 7, 3]
        x = Fraction(d*9*v, u)
        y = Fraction(6*d*d, u*u)
        assert y*y == x*(x-10*d)*(x-17*d)
        assert bit(v, u) == b and symbolic(ps, b) == symbolic(sample, b)
        print("primes", ps, "bit", b, "Selmer dimension", 4)


def conic():
    count = 0
    for m, n in product(range(-12, 13), repeat=2):
        if not (m or n):
            continue
        j = 17*m*m-50*n*n
        a = 17*m*m-40*m*n+50*n*n
        h = 289*m**4+4760*m**3*n-19200*m*m*n*n+14000*m*n**3+2500*n**4
        assert 2*h == 9*j*j-7*a*a and h
        b = Fraction(-a, 3*j)
        c = Fraction(34*m*m-170*m*n+100*n*n, 15*j)
        assert 17*b*b-50*c*c == 1
        t = Fraction(45*j*j, h)
        assert t == 10/(1-7*b*b) == 17/(1-35*c*c)
        x = h*t
        assert x == 5*(3*j)**2
        assert x-10*h == 35*(3*j*b)**2
        assert x-17*h == 7*(15*j*c)**2
        count += 1
    print("conic substitutions", count)


def determinants():
    # Verify the limiting inequalities as functions of log_X(w) at both
    # endpoints. The surface threshold is exact at both endpoints.
    for a in (Fraction(0), Fraction(1, 2)):
        p = Fraction(3, 4)-a/4
        q = Fraction(5, 16)-a/8
        assert p*4/3 == 1-a/3
        assert 2*p+q == Fraction(29, 16)-5*a/8
        for d in range(4, 201):
            l = 3 if d == 4 else (2 if d == 5 else 1)
            assert p+d*q >= 2-a*l/d
    # Surface monomials where one exponent is at most 3.
    for k in range(4, 61):
        count = sum((k-j+1)*(k-j+2)//2 for j in range(4))
        assert count == 2*k*k+2
    # Three-variable monomials of degree k avoiding one leading
    # monomial U^l A^j B^(d-l-j). The last two coordinates have
    # unequal height bounds, so check both first moments.
    for d in range(4, 10):
        for l in range(1, d+1):
            for j in range(d-l+1):
                k = 19
                rows = [(a, b) for a in range(k+1) for b in range(k+1-a)
                        if not (k-a-b >= l and a >= j and b >= d-l-j)]
                t = (k-d+2)*(k-d+1)//2
                assert len(rows) == (k+2)*(k+1)//2-t
                for i, power in ((0, j), (1, d-l-j)):
                    assert sum(3*v[i] for v in rows) == k*len(rows)+(d-3*power)*t
    print("surface and curve weights verified")


if __name__ == "__main__":
    examples()
    conic()
    determinants()
