"""Verify the constants in tame-precision.md and optionally recompute the paths."""
import argparse
from contextlib import chdir
from pathlib import Path
import runpy
from subprocess import run

from cypari2 import Pari


HERE = Path(__file__).resolve().parent
tools = runpy.run_path(str(HERE / "prime-selmer.py"))
height = runpy.run_path(str(HERE / "tame-bockstein.py"))
require = tools["require"]
# Precision, q, generator, a_q, quadratic coefficient, four torus labels.
rows = (
    (1, 23, 5, -8, 6, 1, 0, 0, 1),
    (2, 1453, 2, 14, 39, 50, 16, 16, 19),
    (3, 2663, 5, 48, 703, 374, 684, 684, 1310),
    (4, 673487, 5, 624, 4033, 5567, 67, 67, 5728),
    (5, 2898919, 6, -1864, 142529, 125123, 40645, 40645, 119650),
    (6, 21258733, 5, -6886, 244194, 1191399, 997224, 997224, 179594),
    (8, 1286153287, 3, -31704, 116924972, 421613, 42626506, 42626506, 168808952),
    (9, 4715895383, 5, 63368, 553456378, 2259004572, 889214125, 889214125, 548946097),
)


def check(row, pari, edge):
    n, q, g, aq, moment, a, b, c, d = row
    require(pari.isprime(q) and q % 2 and 19040 % q, q)
    require(all(pow(g, (q-1)//l, q) != 1 for l in tools["divisors"](q-1)), (q, g))
    require(int(pari(f"ellap(E,{q})")) == aq, (q, aq))
    m, h = 11**n, q + 1 - aq
    require(h % 11 and (q-1) % (2*m) == 0, (m, q, h))
    v = height["torus"](q, h)
    for t, z in zip((a, b, c, d), v, strict=True):
        require(0 <= t < m and pow(z, (q-1)//m, q) == pow(g, t*((q-1)//m), q), t)
    require(b == c and 0 <= moment < m, row)
    det = (a*d-b*c) % m
    require(det % 11 and (-4*h*moment*pow(det, -1, m)) % m == 2, (n, det))
    if n <= 3:
        w = {pow(g, j, q): j % m for j in range(q-1)}
        s = sum(tools["backward_symbol"](a, q, edge) * w[a]**2 for a in range(1, q))
        require(s % m == 2*moment % m, (q, s))
    print(f"11^{n}  q={q}  h={h}  det={det}  scalar=2 mod {m}", flush=True)
    return " ".join(map(str, [q, *v])), [n, q, g, m, moment, a, b, c, d]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--program", type=Path, help="recompute the indicated paths using this executable")
    parser.add_argument("--first", type=int, default=1)
    parser.add_argument("--last", type=int, default=6)
    args = parser.parse_args()
    program = args.program.resolve() if args.program else None
    require(1 <= args.first <= args.last <= 9, (args.first, args.last))
    pari = Pari()
    pari("default(nbthreads,1)")
    pari("E=ellinit([0,-27,0,170,0])")
    with chdir(HERE):
        edge = tools["read_table"]()
        height["check_sections"]()
        all_rows = [(row[0], check(row, pari, edge)) for row in rows]
        if program:
            selected = [pair for n, pair in all_rows if args.first <= n <= args.last]
            require(selected, "empty range")
            data = "".join(s + "\n" for s, _ in selected)
            result = run([str(program), str(args.first), str(args.last)],
                         input=data, stdout=-1, text=True, check=True)
            found = [list(map(int, line.split())) for line in result.stdout.splitlines()]
            require(found == [v for _, v in selected], found)
            print("Recomputed paths for", len(selected), "prime levels")
        else:
            print("Checked recorded moments with an independent full path sum through 11^3.")


if __name__ == "__main__":
    main()
