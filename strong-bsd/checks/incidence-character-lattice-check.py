"""Finite algebra checks for incidence-character-lattice.md."""
from functools import reduce
from itertools import combinations, product
from math import comb
from operator import xor


def cases():
    """Test all relative Kummer classes modulo the trivial column."""
    count = 0
    for fixed_dim, relation in ((0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0)):
        def image(c, t):
            if fixed_dim == 2:
                return (c & 1)*t + (c >> 1)*t*4
            return min(c, c ^ relation)*t

        lines = [{image(c, t) for t in range(2**fixed_dim)} for c in range(4)]
        supported = {v for v in product(*lines)
                     if all(v[i]^v[j] in lines[i^j] for i, j in combinations(range(4), 2))}
        common = {tuple(image(c, t) for c in range(4)) for t in range(2**fixed_dim)}
        assert supported == common
        count += len(supported)
    return count


def span(xs):
    a = {0}
    for x in xs:
        a |= {u ^ x for u in a}
    return a


def fixed():
    base = (-1, 2, 3, 5, 7, 17, 15121)

    def square(x):
        bits = 0
        for i, p in enumerate(base):
            if p == -1:
                if x < 0:
                    bits |= 1
                    x *= -1
                continue
            while x % p == 0:
                x //= p
                bits ^= 1 << i
        assert x == 1
        return bits

    def pair(x, y):
        return square(x) + 128*square(y)

    def torsion(d):
        return [pair(170, -10*d), pair(10*d, -70)]

    support = [pair(d, 1) for d in (-3, 15121)] + [pair(1, d) for d in (-3, 15121)]
    denominator = span(torsion(1) + support)
    assert len(denominator) == 64
    free = [pair(1, -1), pair(2, -2), pair(-30, -70), pair(170, 30)]
    kernel = [bits for bits in range(16)
              if reduce(xor, (free[i] for i in range(4) if bits >> i & 1), 0) in denominator]
    assert kernel == [0, 4, 8, 12]
    assert span(torsion(15121)) & span(torsion(-3)) == {0}


def check_model(d, regular, k, coeffs):
    """Check all possible torsion shifts by the linear constraints they impose.

    The free lattice is either Z[G] with regular G-action and its character columns,
    or the diagonal rational character lattice with a torsion-valued shear.
    In the second model sigma_i changes the torsion coordinate by the parity sum
    of the free coordinates A containing i. Its true nontrivial character point
    sublattices consist of doubles.
    """
    n = 1 << d
    if regular:
        cols = [[(-1)**((c & g).bit_count()) for g in range(n)] for c in range(n)]
    else:
        cols = [[int(c == g)*(1+(c != 0)) for g in range(n)] for c in range(n)]

    def act(i, pt):
        if regular:
            return tuple(pt[g ^ (1 << i)] for g in range(n)), 0
        return (tuple((-1 if c >> i & 1 else 1)*x for c, x in enumerate(pt)),
                sum(x for c, x in enumerate(pt) if c >> i & 1) % 2)

    subset = {mask: tuple(sum(coeffs[c]*cols[c][j] for c in range(n) if c & mask == mask)
                          for j in range(n)) for mask in range(n) if mask.bit_count() <= k}
    direct = all(x % (1 << k) == 0 for x in subset[0])
    torsion_needed = False
    for level in range(k):
        required = {}

        def impose(mask, bit):
            if required.setdefault(mask, bit) != bit:
                return False
            return True

        halves = {}
        for mask, pt in subset.items():
            if mask.bit_count() >= k-level:
                continue
            if any(x % 2 for x in pt):
                assert not direct
                return False, False
            half = tuple(x//2 for x in pt)
            halves[mask] = half
            if not impose(mask, 0):
                assert not direct
                return False, False
            for i in range(d):
                j = mask | (1 << i)
                acted, extra = act(i, half)
                assert tuple(x-y for x, y in zip(half, acted)) == subset[j]
                if not impose(j, extra):
                    assert not direct
                    return False, False
        if level == 0:
            corrections = {}
            for mask in reversed(range(n)):
                corrections[mask] = required.get(mask, 0) ^ reduce(
                    xor, (v for c, v in corrections.items() if c & mask == mask), 0)
            assert all(reduce(xor, (v for c, v in corrections.items() if c & mask == mask), 0)
                       == t for mask, t in required.items())
            torsion_needed = any(corrections.values())
        subset = halves
    assert direct
    return True, torsion_needed


def models():
    ncases = torsion_cases = 0
    for d, regular in product((1, 2), (False, True)):
        for k in range(1, d+1):
            count = 0
            for v in product(range(1 << k), repeat=1 << d):
                passed, shifted = check_model(d, regular, k, v)
                ncases += 1
                count += passed
                torsion_cases += shifted
            log_count = (sum(comb(d, i)*min(i, k) for i in range(d+1))
                         if regular else (1 << d)-1)
            assert count == 1 << log_count
    for k in (1, 2, 3):
        for regular in (False, True):
            for i in range(64):
                # Include actual projected vectors for the regular character lattice.
                vec = [(i >> (j % 6)) & 1 for j in range(8)]
                v = [sum(x*(-1)**((g & j).bit_count()) for g, x in enumerate(vec))
                     for j in range(8)] if regular else [x * (1 << k) for x in vec]
                passed, _ = check_model(3, regular, k, v)
                assert passed
                ncases += 1
    assert torsion_cases > 0
    return ncases, torsion_cases


fixed()
print("Galois alignment patterns", cases())
print("lattice models and forced torsion corrections", models())
