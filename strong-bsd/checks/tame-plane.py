"""Exact binary forms, relative products and norm relations for tame planes."""
from itertools import product
from math import gcd, prod
from pathlib import Path
import runpy

fields = runpy.run_path(str(Path(__file__).with_name("prime-selmer-fields.py")))
tools, require = fields["tools"], fields["require"]
bad = 2, 5, 7, 17
examples = (
    (3, 37, 2, 157, 5, (1, 0, 1)),
    (3, 19, 2, 163, 2, (1, 2, 2)),
    (5, 11, 2, 41, 6, (4, 2, 2)),
    (5, 41, 6, 71, 7, (4, 3, 1)),
    (7, 29, 2, 43, 3, (1, 6, 4)),
    (3, 19, 2, 37, 2, None),
)


def prime_data(p, q, g, edge):
    require(19040 % q and (q-1) % (2*p) == 0 and q > 2, (p, q))
    require(all(q % l for l in range(2, q)), q)
    h = 1 + sum((y*y-x*(x-10)*(x-17)) % q == 0 for x in range(q) for y in range(q))
    require(h % p, (p, q, h))
    w = {pow(g, i, q): i % p for i in range(q-1)}
    require(len(w) == q-1 and 0 not in w, g)
    c = [0]*p
    for a in range(1, (q+1)//2):
        c[w[a]] += tools["backward_symbol"](a, q, edge)
    return w, c, q+1-h


def check(p, q, g, r, f, expected, edge):
    w, c, aq = prime_data(p, q, g, edge)
    u, d, ar = prime_data(p, r, f, edge)
    C = [[0]*p for _ in range(p)]
    cells = list(product(range(p), repeat=2))
    for a in range(1, q*r):
        if gcd(a, q*r) == 1:
            C[w[a % q]][u[a % r]] += tools["backward_symbol"](a, q*r, edge)
    require(all(C[i][j] % 2 == 0 for i, j in cells), "even")
    C = [[z//2 for z in row] for row in C]
    # Projection to each prime, as an exact Hecke relation in the group ring.
    for a, x, v, rows in [(ar, c, w[r % q], C), (aq, d, u[q % r], list(zip(*C)))]:
        for i in range(p):
            require(sum(rows[i]) == a*x[i]-x[(i-v) % p]-x[(i+v) % p], "projection")
    require(sum(map(sum, C)) == 0 and not sum(c) and not sum(d), "mass")
    A, B, D = (sum(C[i][j]*fun(i, j) for i, j in cells) % p
               for fun in (lambda i, j: i*i, lambda i, j: 2*i*j, lambda i, j: j*j))
    print("p,q,r", p, q, r, "traces", aq, ar, "form", A, B, D)
    if expected is None:
        require(B == 2, "cross term at three")
        return
    require((A, B, D) == expected and pow((B*B-4*A*D) % p, (p-1)//2, p) == p-1,
            "anisotropic")
    total = p**(2*p-2)
    for x, y in [(1, k) for k in range(p)] + [(0, 1)]:
        if not y:
            beta, fac = c, ar-2
        elif not x:
            beta, fac = d, aq-2
        else:
            beta = [0]*p
            for i, j in cells:
                beta[(x*i+y*j) % p] += C[i][j]
            fac = 1
        require(not sum(beta) and sum(i*t for i, t in enumerate(beta)) % p == 0,
                "first two coefficients")
        lead = sum(i*(i-1)*t for i, t in enumerate(beta)) % p
        require(lead and (lead*fac-A*x*x-B*x*y-D*y*y) % p == 0, "nonzero lead")
        degrees = tuple(p if (x*w[l % q]+y*u[l % r]) % p else 1 for l in bad)
        norm = fields["norm"](beta)
        den = p*p*prod(2**(p//t-1) for t in degrees)
        require(norm > 0 and norm % den == 0 and norm // den % p, "relative order")
        total *= norm // den
        print((x, y), beta, degrees, norm, norm // den)
    print("plane product", total)
    if (q, r) == (37, 157):
        require(C == [[11, 5, 7], [-20, -20, -6], [5, 11, 7]] and total == 1296, C)
    return total


def main():
    edge = tools["read_table"]()
    for row in examples:
        check(*row, edge)


if __name__ == "__main__":
    main()
