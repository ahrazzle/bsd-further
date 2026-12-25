"""Checks for incidence-character-quartic.md. Run with Python 3."""
from fractions import Fraction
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
    assert ranks == [1, 4, 6, 8, 10, 12, 14, 15, 15]
    assert sorted(pivots(rows)) == [i for i in range(1, 19) if i not in (2, 5, 8)]
    certificate = [0x00001, 0x00069, 0x00402, 0x24924, 0x00804,
                   0x1b4de, 0x00008, 0x001d5, 0x02000, 0x01810]
    certificate += ([0x0402b, 0x01620, 0x080e5, 0x14a00, 0x39800],
                    [0x041cb, 0x3d620, 0x08105, 0x28a00, 0x05800])[b]
    assert set(certificate) <= set(rows) and len(pivots(certificate)) == 15
    # Columns for T1, T2 and the new point.
    classes = [0b000010110 + (0b111100111 << 9),
               0b111100110 + (0b000001111 << 9),
               0b110000000 + (0b101000000 << 9)]
    assert len(span(classes)) == 8
    assert not any((c & r).bit_count() % 2 for c in classes for r in rows)
    return rows


def forms(u, v):
    return (u, v, 9*v-10*u, (9*v-17*u)//4)


def psi(x):
    return 3*x**4 - 108*x**3 + 1020*x**2 - 28900


def examples():
    assert psi(17) == -119**2 and psi(20) < 0 < psi(21)
    sample = forms(179, 383)
    assert all(map(prime, sample))
    for b, u, v in ((0, 1085459, 3598943), (1, 1199699, 4398623)):
        assert (u % M, v % M) == (179, 383)
        assert 21*u < 9*v < 46*u
        ps = forms(u, v)
        assert len(set(ps)) == 4 and all(map(prime, ps))
        d = prod(ps)
        assert [d % p for p in (8, 5, 7, 17)] == [1, 4, 6, 15]
        x = Fraction(d*9*v, u)
        y = Fraction(6*d*d, u*u)
        assert y*y == x*(x-10*d)*(x-17*d)
        assert bit(v, u) == b and symbolic(ps, b) == symbolic(sample, b)
        print("primes", ps, "bit", b, "Selmer dimension", 3)


def local():
    n = 0
    for p in range(11, 151):
        if not prime(p) or p in S:
            continue
        ap = -sum(1-2*bit(x*(x-10)*(x-17), p)
                  for x in range(p) if x*(x-10)*(x-17) % p)
        count = total = 0
        for u in range(p):
            for v in range(p):
                d = (u*v*(9*v-10*u)*(9*v-17*u)*pow(4, -1, p)) % p
                if d:
                    count += 1
                    total += 1 - 2*bit(d, p)
        assert count == (p-1)*(p-3) and total == -(p-1)*ap
        for x in (Fraction(0), Fraction(1, 2), Fraction(1)):
            assert 1+x*x/p+(p-3)*x*total/(p*count) == 1-ap*x/p+x*x/p
        n += 1
    print("local sign laws through 150", n)


if __name__ == "__main__":
    examples()
    local()
