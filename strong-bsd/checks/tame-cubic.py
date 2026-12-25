"""Check the four cubic subfields, the norm ratios and the second descent."""
from contextlib import chdir
from math import prod
from pathlib import Path
import runpy

from cypari2 import Pari


HERE = Path(__file__).resolve().parent
PLANE = runpy.run_path(str(HERE / "tame-plane.py"))
require = PLANE["require"]
BAD = (2, 5, 7, 17)
# Cubic number, F_3 direction, half-symbol coefficients, norm, relative ratio.
CASES = (
    (1, 1, 1, (16, -8, -8), 576, 16),
    (2, 0, 1, (4, 4, -8), 144, 1),
    (3, 1, 2, (-2, -2, 4), 36, 1),
    (4, 1, 0, (1, -2, 1), 9, 1),
)


def verify(p):
    edge = PLANE["tools"]["read_table"]()
    w, q, _ = PLANE["prime_data"](3, 37, 2, edge)
    u, r, _ = PLANE["prime_data"](3, 157, 5, edge)
    values = []
    for k, a, b, c, expected, relative in CASES:
        cond = 37**(a != 0) * 157**(b != 0)

        def direction(t):
            return (a * w.get(t % 37, 0) + b * u.get(t % 157, 0)) % 3

        split = [l for l in BAD if direction(l) == 0]
        p(f"initfield({k})")
        require(list(p("Split")) == split and int(p("K.disc")) == cond**2, k)
        if a and b:
            h = [0, 0, 0]
            for t in range(1, (cond + 1) // 2):
                if t % 37 and t % 157:
                    h[direction(t)] += PLANE["tools"]["backward_symbol"](t, cond, edge)
        else:
            h = q if a else r
        require(tuple(h) == c, (k, h))
        i, j = h[0] - h[2], h[1] - h[2]
        norm = i*i - i*j + j*j
        require(norm == expected == relative * 9 * 4**len(split), k)
        values.append(relative)
        print("field", k, "conductor", cond, "split", split, "half sums", h,
              "norm", norm, "relative", relative)
    require(3**4 * prod(values) == 1296, values)
    print("compositum relative", 3**4 * prod(values))


if __name__ == "__main__":
    pari = Pari()
    pari.allocatemem(128_000_000, 800_000_000, silent=True)
    pari("default(nbthreads,1)")
    pari.set_real_precision(60)
    with chdir(HERE):
        pari.read("tame-cubic-four.gp")
        pari.read("tame-cubic-search.gp")
        verify(pari)
