"""Test the position matrices of tame-prescribed.md over finite cyclic groups."""
from collections import Counter
from random import Random


def smith(matrix, p, b):
    """Elementary exponents by independent elimination modulo p**b."""
    mod = p**b
    a = [[x % mod for x in row] for row in matrix]
    n = len(a)
    powers = {0: b}

    def order(x):
        if x not in powers:
            powers[x] = 1 + order(x // p) if x % p == 0 else 0
        return powers[x]

    result = []
    for k in range(n):
        e, i, j = min((order(a[i][j]), i, j)
                      for i in range(k, n) for j in range(k, n))
        if e == b:
            result.extend([b] * (n-k))
            break
        a[i], a[k] = a[k], a[i]
        for row in a:
            row[j], row[k] = row[k], row[j]
        v = p**e
        f = pow(a[k][k] // v, -1, mod)
        for l in range(k, n):
            a[k][l] = f*a[k][l] % mod
        assert a[k][k] == v
        for i in range(k+1, n):
            t, rem = divmod(a[i][k], v)
            assert rem == 0
            for j in range(k, n):
                a[i][j] = (a[i][j]-t*a[k][j]) % mod
        result.append(e)
    return Counter(result)


def lift(p, a, d, rng):
    """Random skew-Hermitian W reducing to the fixed pairing matrix."""
    n, mod = p**a, p**(3*a)
    raw = [[[rng.randrange(mod) for _ in range(n)]
            for _ in range(d)] for _ in range(d)]
    for i in range(d):
        for j in range(d):
            raw[i][j][0] += int(i % 2 == 0 and j == i+1) - sum(raw[i][j]) % p
    return [[[(raw[i][j][h] - raw[j][i][-h]) % mod for h in range(n)]
             for j in range(d)] for i in range(d)]


def positions(p, a, t, m):
    """Triples (prime, place index, number of positions at that prime)."""
    return [(i, j, p**min(m, a-k)) for i, k in enumerate(t)
            for j in range(p**min(m, a-k))]


def project(w, pts, n, mod):
    """Form pi W iota by summing the coefficients on the two cosets."""
    return [[sum(w[i][j][(l-h) % len(w[i][j])]
                 for h in range(y, n, dy)
                 for l in range(x, len(w[i][j]), dx)) % mod
             for j, y, dy in pts] for i, x, dx in pts]


def check(p, a, t, seed):
    b, mod = 3*a, p**(3*a)
    w = lift(p, a, len(t), Random(seed))
    data = []
    for m in range(a+1):
        pts = positions(p, a, t, m)
        graph = project(w, pts, p**m, mod)
        exps = [max(0, k+m-a) for k in t]
        assert all((x + graph[j][i]) % mod == 0
                   for i, row in enumerate(graph) for j, x in enumerate(row))
        assert all(x % p**min(exps[pts[i][0]], exps[pts[j][0]]) == 0
                   for i, row in enumerate(graph) for j, x in enumerate(row))
        expected = Counter(exps[i] for i, _, _ in pts)
        assert smith(graph, p, b) == expected
        if m:
            layers = sum(k*c for k, c in expected.items())
            analytic = sum(p**(s-(s+k-a)) for s in range(1, m+1)
                           for k in t if s+k > a)
            assert layers == analytic
        for smaller, old_graph, old_exps in data:
            parent = {(j, y): h for h, (j, y, _) in enumerate(smaller)}
            sizes = {j: n for j, _, n in smaller}
            to_old = [parent[i, x % sizes[i]] for i, x, _ in pts]
            for row, target in enumerate(to_old):
                sums = [0]*len(smaller)
                for h, v in enumerate(graph[row]):
                    sums[to_old[h]] += v
                i = pts[row][0]
                f = p**(exps[i]-old_exps[i])
                assert all((x-f*y) % mod == 0 for x, y in
                           zip(sums, old_graph[target], strict=True))
        data.append((pts, graph, exps))
    return sorted((e, c) for e, c in expected.items() if e)


if __name__ == "__main__":
    for p, a, t in ((3, 3, [1, 1, 2, 2, 3, 3]),
                    (3, 4, [1, 1, 2, 2, 2, 2, 4, 4]),
                    (5, 3, [1, 1, 2, 2, 3, 3]),
                    (11, 2, [1, 1, 2, 2, 2, 2])):
        for seed in (0, 1, 2, 3):
            counts = check(p, a, t, seed)
        print("p", p, "depth", a, "(exponent, multiplicity)", counts)
