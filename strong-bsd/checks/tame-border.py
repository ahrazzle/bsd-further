"""Test the rank-two regulator with local p-torsion, at one prime and pairs."""
import argparse
from contextlib import chdir
from fractions import Fraction
from math import gcd
from pathlib import Path
from subprocess import run
import runpy


HERE = Path(__file__).resolve().parent
A = runpy.run_path(str(HERE / "prime-selmer.py"))
B = runpy.run_path(str(HERE / "tame-bockstein.py"))
require = A["require"]
P, Q = B["points"]
plus, minus, multiple, denom = (B[n] for n in ("plus", "minus", "multiple", "d"))
# p, q, generator, order, two columns of U, moment
SINGLE = (
    (3, 31, 3, 36, (1, 3), (-5, 3), 1),
    (3, 43, 3, 48, (6, 0), (2, 8), 1),
    (5, 61, 2, 60, (5, 0), (2, 6), 4),
    (5, 191, 19, 200, (10, 0), (0, 10), 2),
    (7, 127, 3, 140, (3, 5), (-11, 5), 0),
    (11, 331, 3, 308, (4, 30), (-10, 2), 0),
    (11, 727, 5, 704, (25, 17), (-6, 10), 8),
    (11, 2707, 2, 2640, (20, 0), (6, 44), 1),
    (11, 8273, 3, 8228, (1, 76), (-27, 5), 6),
)
# p, q, generator, trace, r, generator, trace, mixed coefficient
PAIRS = (
    (3, 31, 3, -4, 43, 3, -4, 1),
    (3, 43, 3, -4, 61, 2, 2, 1),
    (3, 61, 2, 2, 73, 5, -10, 2),
    (5, 61, 2, 2, 191, 19, -8, 0),
    (5, 251, 6, 12, 271, 6, -8, 0),
    (7, 127, 3, -12, 701, 2, -26, 2),
    (11, 331, 3, 24, 727, 5, 24, 0),
    (13, 937, 5, -50, 2731, 3, -76, 4),
    (13, 937, 5, -50, 4733, 5, 54, 2),
    (11, 8317, 6, 46, 10781, 10, 90, 4),
)


def local(p, q, g, h):
    require(gcd(q, 19040) == 1 and (q-1) % p == h % p == 0, q)
    require(A["sieve"](q)[q] and A["sieve"](p)[p], (p, q))
    order = 1 + sum(1 if not t else 2 if t == 1 else 0
                    for t in (pow(x*(x-10)*(x-17), (q-1)//2, q) for x in range(q)))
    require(order == h, q)
    w = {pow(g, i, q): i % p for i in range(q-1)}
    require(len(w) == q-1 and 0 not in w and w[q-1] == 0, q)
    return w


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def point(v):
    def m(n, T):
        return multiple(abs(n), T if n >= 0 else minus(T))
    return plus(m(v[0], P), m(v[1], Q))


def single(row, edge):
    p, q, g, h, u, v, expected = row
    w = local(p, q, g, h)
    index = det(u, v)
    require(index > 0 and h % index == 0, row)
    # The column lattice maps to zero. It is the full kernel iff for each
    # l | index there is no nonzero combination modulo l divisible in the
    # ambient integer lattice by l and still reducing to zero after division.
    for col in (u, v):
        require(denom(point(col)) % q == 0, (q, col))
    for l in A["divisors"](index):
        for a, b in [(1, i) for i in range(l)] + [(0, 1)]:
            raw = [a*x + b*y for x, y in zip(u, v)]
            if all(x % l == 0 for x in raw):
                # Center before dividing to keep rational heights small.
                if 2*b > l:
                    raw = [z-l*y for z, y in zip(raw, v)]
                col = [x//l for x in raw]
                require(denom(point(col)) % q, (q, l, col))

    def entry(T, X):
        Y, R = plus(X, X), plus(T, T)
        z = Fraction(denom(plus(Y, minus(R))), denom(plus(Y, minus(T)))*denom(R))
        return w[B["residue"](z, q)]

    U, V = point(u), point(v)
    mat = [[entry(T, X) for X in (U, V)] for T in (P, Q)]
    arithmetic = (-2*(h//index)*det(*mat)*pow(4, -1, p)) % p
    moment = sum(w[j]**2 * A["backward_symbol"](j, q, edge) for j in range(1, (q+1)//2)) % p
    require(moment == arithmetic == expected, (row, moment, mat))
    print("single", p, q, "index", index, "entries", mat, "coefficient", moment)


def pair(row, edge):
    p, q, g, a, r, f, b, expected = row
    h, k = q+1-a, r+1-b
    w, v = local(p, q, g, h), local(p, r, f, k)
    x, y, z, t = (w[j] for j in B["torus"](q, h))
    X, Y, Z, T = (v[j] for j in B["torus"](r, k))
    mixed = (x*T + t*X - y*Z - z*Y)*pow(2, -1, p) % p
    require(mixed == expected, (row, mixed))
    if q*r <= 20_000:
        exact = 2*sum(w[j % q]*v[j % r]*A["backward_symbol"](j, q*r, edge)
                      for j in range(1, (q*r+1)//2) if j % q and j % r)
        require(exact % p == expected, (row, exact))
    print("pair", p, q, r, "coefficient", mixed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--program", type=Path, help="recompute all pair moments with this executable")
    args = parser.parse_args()
    program = args.program.resolve() if args.program else None
    with chdir(HERE):
        edge = A["read_table"]()
        B["check_sections"]()
        for row in SINGLE:
            single(row, edge)
        for row in PAIRS:
            pair(row, edge)
        if program:
            cmd = [str(program)] + [str(k) for p, q, _, _, r, *_ in PAIRS for k in (p, q, r)]
            output = run(cmd, check=True, text=True, stdout=-1).stdout.splitlines()
            found = [tuple(map(int, line.split())) for line in output]
            expected = [(*row[:7], 0, row[7], 0) for row in PAIRS]
            require(found == expected, found)
            print("All mixed paths recomputed")
        else:
            print("Used recorded mixed path sums for conductors above 20000.")


if __name__ == "__main__":
    main()
