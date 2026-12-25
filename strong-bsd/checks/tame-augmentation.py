"""Small exact checks for the augmentation filtration and the F_3 cubic lemma."""
from itertools import combinations_with_replacement, product
from math import comb, prod


def require(test, detail):
    if not test:
        raise ValueError(detail)


def rank(rows, p):
    pivots = {}
    for v in rows:
        for j in range(len(v)):
            a = v[j]
            if a % p:
                if j in pivots:
                    v = [(x-a*y) % p for x, y in zip(v, pivots[j])]
                else:
                    pivots[j] = [(x*pow(a, -1, p)) % p for x in v]
                    break
    return len(pivots)


def determinant(v):
    if len(v) == 3:
        a, b, c = v
        return a*c-b*b
    a, b, c, d, e, f = v
    return a*d*f+2*b*c*e-a*e*e-d*c*c-f*b*b


def singular_rows(s):
    n = s*(s+1)//2
    cols = list(combinations_with_replacement(range(n), s))
    zero = [v for v in product(range(3), repeat=n) if determinant(v) % 3 == 0]
    rows = ([prod(v[i] for i in col) % 3 for col in cols] for v in zero)
    r = rank(rows, 3)
    require((s, len(zero), len(cols), r) in [(2, 9, 6, 4), (3, 261, 56, 55)], s)
    print("F_3 size, singular, monomials, rank", s, len(zero), len(cols), r)


def weight(a, p):
    if not a:
        return 10**9
    t = 0
    while a % p == 0:
        a //= p
        t += p-1
    return t


def evaluation(p, f, w):
    # Compute f(xi^w) integrally in Z[t]/Phi_p(1+t).
    coeff = [0]*p
    for a, b in f:
        v = [b]+[0]*(p-1)
        for i, k in zip(a, w):
            for _ in range(i):
                v = [v[(j-k) % p]-v[j] for j in range(p)]
        coeff = [x+y for x, y in zip(coeff, v)]
    v = [sum((coeff[j]-coeff[-1])*comb(j, i) for j in range(i, p-1))
         for i in range(p-1)]
    return min(weight(x, p)+i for i, x in enumerate(v))


def test_order(p, t):
    indices = list(product(range(p), repeat=t))[1:]
    count = 0
    for n in range(1, 2*t*(p-1)+1):
        support = [a for a in indices if sum(a) <= n and (n-sum(a)) % (p-1) == 0]
        f = [(a, (i % (p-1)+1)*p**((n-sum(a))//(p-1))) for i, a in enumerate(support)]
        require(min(sum(a)+weight(b, p) for a, b in f) == n, "weight")
        require(min(evaluation(p, f, w) for w in indices) == n, (p, t, n))
        count += 1
    print("p, dimension, orders", p, t, count)


if __name__ == "__main__":
    for s in [2, 3]:
        singular_rows(s)
    for p, t in [(3, 3), (5, 2), (7, 2)]:
        test_order(p, t)
