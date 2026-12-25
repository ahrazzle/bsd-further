"""Finite algebra for cassels-biquadratic.md."""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

rng = Random(301209)
counts = Counter()


def span(gens):
    s = {0}
    for g in gens:
        s.update([v ^ g for v in s])
    return s


def dim(space):
    assert len(space).bit_count() == 1
    return len(space).bit_length()-1


def independent(n, k):
    b = [1 << i for i in range(n)]
    assert k <= n
    if n > 1:
        for _ in range(5*n):
            i, j = rng.sample(range(n), 2)
            b[i] ^= b[j]
    return b[:k]


def v2(z):
    a = abs(z.numerator)
    b = z.denominator
    assert a
    return (a & -a).bit_length() - (b & -b).bit_length()


def skew_exponents(matrix):
    # Orthogonalize over Z_(2) by a minimum-valuation pivot, keeping both
    # entries in every nontrivial elementary divisor pair.
    exps = []
    while matrix:
        n = len(matrix)
        val, i, j = min((v2(matrix[i][j]), i, j)
                        for i in range(n) for j in range(i+1, n) if matrix[i][j])
        assert val >= 0
        if val:
            exps.extend([val, val])
        keep = [k for k in range(n) if k not in (i, j)]
        m = matrix
        matrix = [[m[k][l] - (m[i][k]*m[j][l] - m[j][k]*m[i][l])/m[i][j]
                   for l in keep] for k in keep]
    return exps


def glue(left, right, k):
    # The original lattice has orthogonal pairs scaled by 2^a.
    # Enlarge along a diagonal binary k-space, and double the form.
    exps = left + right
    n = len(exps)
    pairs = [x | (y << len(left))
             for x, y in zip(independent(len(left), k), independent(len(right), k))]
    basis = pairs[:]
    for i in range(n):
        if (1 << i) not in span(basis):
            basis.append(1 << i)
    assert len(basis) == n

    def gram(i, j):
        x, y = basis[i], basis[j]
        value = sum(((x >> r & 1)*(y >> (r+1) & 1)
                     - (x >> (r+1) & 1)*(y >> r & 1)) << (exps[r]+1)
                    for r in range(0, n, 2))
        return Fraction(value, 1 << ((i < k)+(j < k)))

    matrix = [[gram(i, j) for j in range(n)] for i in range(n)]
    assert all(z.denominator == 1 for row in matrix for z in row)
    out = skew_exponents(matrix)
    assert sum(out) == sum(exps) + n - 2*k

    def defect(j):
        survive = sum(1 << i for i, a in enumerate(exps) if a >= j)
        U = {x for x in span(pairs) if x & ~survive == 0}
        def pair(x, y):
            return sum((x >> i & 1)*(y >> (i ^ 1) & 1)
                       for i, a in enumerate(exps) if a == j) % 2
        rad = {x for x in U if all(not pair(x, y) for y in U)}
        return dim(U) + dim(rad)
    return out, defect


def logsize(a, j):
    return sum(min(e, j) for e in a)


def test_towers():
    profile = lambda m: [x for _ in range(m//2) for x in [rng.randint(1, 6)]*2]
    for _ in range(75):
        main = profile(2)
        maxima = Counter()
        for k in range(3):
            a, b, c = profile(4), profile(4), profile(6-2*k)
            A_a, _ = glue(main, a, 0)
            A_b, _ = glue(main, b, 0)
            A_c, _ = glue(main, c, 0)
            B_c, bottom = glue(a, b, k)
            delta_top = len(main)*2 + 2*k
            u = (len(A_c) + len(B_c) - delta_top)//2
            L, top = glue(A_c, B_c, u)
            for j in range(1, 11):
                # h=2^(j-1). Compute R directly from discriminant groups.
                value = sum(logsize(field, j) for field in (A_a, A_b, A_c))
                value -= logsize(L, j+1)
                diff = 2*logsize(main, j-1) - value
                assert diff == bottom(j) + top(j+1)
                assert diff >= 0 and diff % 2 == 0
                maxima[j] = max(maxima.get(j, value), value)
                counts['finite tower levels'] += 1
                counts['strict inequalities'] += bool(diff)
                counts['fractional quotients'] += value < 0
        for j in (8, 9, 10):
            assert maxima[j] == 2*logsize(main, j-1)
            counts['eventual maxima'] += 1


def local_test():
    for a in (1, 2, 3):
        for b in {1, 2, 3}-{a}:
            F = [0, a, b, a ^ b]
            fixed = {x for x in F if F[x] == x}
            fixed2 = {x for x in F if F[F[x]] == x}
            norms = {x ^ F[x] for x in fixed2}
            assert norms <= fixed
            assert dim(fixed) - dim(norms) + dim(fixed2) == 2*dim(fixed)
            counts['inert norm models'] += 1


def prime_to_order_test(p, modulus, runs):
    # Kernel of a convolution on the regular module of C_p x C_p.
    # Count fixed classes in the full group and in each order-p subgroup.
    pts = list(product(range(p), repeat=2))
    index = {g: i for i, g in enumerate(pts)}
    perm = [[index[((x+a) % p, (y+b) % p)] for x, y in pts] for a, b in pts]
    lines = [index[1, i] for i in range(p)] + [index[0, 1]]
    for iteration in range(runs):
        # Filter one representative row first to limit enumeration cost.
        coeff = [rng.randrange(modulus) for _ in pts]
        if iteration % 2 == 0:
            coeff[0] = -sum(coeff[1:]) % modulus
        rows = [[(i, c) for i, c in zip(row, coeff) if c] for row in perm]
        orders = Counter()
        for v in product(range(modulus), repeat=len(pts)):
            if any(sum(v[i]*c for i, c in row) % modulus for row in rows):
                continue
            orders['space'] += 1
            orders['trivial'] += len(set(v)) == 1
            for g in lines:
                orders[g] += all(v[i] == v[j] for i, j in enumerate(perm[g]))
        lhs = 1
        for g in lines:
            lhs *= orders[g]
        assert lhs == orders['space'] * orders['trivial']**p
        counts['coprime actions'] += 1
        counts['coprime kernel elements'] += orders['space']


def selector_test():
    for prime in [2, 3, 5, 7, 11]:
        for bound in range(1, 7):
            for a, b, rank, divisible in product(range(5), range(5), range(3), range(2)):
                def norm(k):
                    return prime ** (k*(rank+divisible)+2*min(k, a)+2*min(k, b))
                stable = norm(bound) == norm(bound+1)
                assert stable == (rank+divisible == 0 and max(a, b) <= bound)
                if stable:
                    assert norm(bound) == prime**(2*a+2*b)
                counts['primary selectors'] += 1


if __name__ == '__main__':
    local_test()
    test_towers()
    selector_test()
    for p, modulus, runs in [(2, 3, 45), (2, 9, 12), (3, 2, 50), (3, 4, 3)]:
        prime_to_order_test(p, modulus, runs)
    print(dict(counts))
