"""Integral module checks for the two reflection eigenspaces at conductor 389.

The test varies the rational correction terms in (5). It does not need to
compute the CM points. All linear algebra uses the Python standard library.
"""

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def unit(j):
    return {j: 1}


def combine(*terms):
    ans = {}
    for a, v in terms:
        for j, z in v.items():
            ans[j] = ans.get(j, 0) + a * z
    return {j: z for j, z in ans.items() if z}


def add(v, w):
    return combine((1, v), (1, w))


def sub(v, w):
    return combine((1, v), (-1, w))


def apply(A, v, n=1):
    for _ in range(n):
        v = combine(*((z, A[j]) for j, z in v.items()))
    return v


def rank2(cols):
    pivots = {}
    for v in cols:
        x = sum(1 << i for i, z in v.items() if z % 2)
        while x:
            i = x.bit_length() - 1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def determinant(cols):
    n = len(cols)
    a = [[v.get(j, 0) for j in range(n)] for v in cols]
    prev = sign = 1
    for i in range(n - 1):
        j = next(k for k in range(i, n) if a[k][i])
        if i != j:
            a[i], a[j] = a[j], a[i]
            sign *= -1
        for k in range(i + 1, n):
            for j in range(i + 1, n):
                q, r = divmod(a[i][i] * a[k][j] - a[k][i] * a[i][j], prev)
                assert not r
                a[k][j] = q
        prev = a[i][i]
    return sign * a[-1][-1]


def model(seed, highest=7):
    p, v, cv, w2 = map(unit, range(4))
    p2 = add(v, cv)
    W = [{}, {}, w2]
    # W_2 plus its conjugate is 3P_1 + P_2 for the example in the quartic note.
    sigma = [p, v, cv, combine((3, p), (1, p2), (-1, w2))]
    c = [p, cv, v, w2]
    plus, minus = [p, p2, w2], [sub(v, cv)]
    rows = []
    for a in range(2, highest + 1):
        D = 1 << (a - 1)
        if a >= 3:
            m = D // 4
            u, b = seed * a - a, seed - a * a
            eta = combine((2 * u, p), (b, p2))
            r = combine((-2, W[a - 1]), (-1, W[a - 2]), (1, eta))
            X = [unit(len(c) + j) for j in range(2 * m)]
            W.append(X[0])
            sigma.extend(X[1:] + [sub(r, X[0])])
            c.extend(
                [X[0]]
                + [
                    sub(apply(sigma, r, 2 * m - j), X[2 * m - j])
                    for j in range(1, 2 * m)
                ]
            )
            plus.append(X[0])
            for j in range(1, m):
                y = apply(c, X[j])
                plus.append(add(X[j], y))
                minus.append(sub(X[j], y))
            y = apply(c, X[m])
            assert add(X[m], y) == combine(
                (-2, apply(sigma, W[a - 1], m)), (-1, W[a - 2]), (1, eta)
            )
            if a == 3:
                minus.append(
                    combine((1, X[m]), (1, apply(sigma, w2)), (-u, p), (-b, v))
                )
            else:
                minus.append(sub(X[m], y))

        basis = list(map(unit, range(D + 2)))
        assert len(c) == len(sigma) == D + 2
        assert len(plus) == D // 2 + 2 and len(minus) == D // 2
        for e in basis:
            assert apply(sigma, e, D) == apply(c, e, 2) == e
            assert apply(sigma, apply(c, apply(sigma, apply(c, e)))) == e
        assert all(apply(c, z) == z for z in plus)
        assert all(add(apply(c, z), z) == {} for z in minus)
        norms = [add(e, t) for e, t in zip(basis, c)]
        rank = rank2(norms)
        # The quotient of the whole lattice by the two sign groups
        # is the image of 1+c modulo two.
        assert abs(determinant(plus + minus)) == 1 << rank
        dims = (len(plus) - rank, len(minus) - rank)
        assert dims == ((2, 0) if a == 2 else (3, 1))
        live = W[max(2, a - 1) :]
        assert rank2(norms + [p] + live) == len(plus)
        assert rank2(norms + W[2 : a - 1]) == rank
        rows.append((a, *dims, rank))
    return rows


if __name__ == "__main__":
    results = [model(k) for k in range(4)]
    assert all(rows == results[0] for rows in results)
    print("Four integral module models passed, including old norm classes.")
    print("layer, dim C^0, dim C^1, log2 index of the sum of both signs")
    for row in results[0]:
        print(*row)
