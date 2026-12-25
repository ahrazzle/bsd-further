"""Check the level data from cassels-cyclotomic.cc and the index identities."""
from math import comb
import sys


def phi(i):
    return 2 * 3**(i-1)


def order3(x):
    assert x
    n = 0
    while x % 3 == 0:
        n += 1
        x //= 3
    return n


def valuation(row):
    # Compute in Z[Z]/(1+Z^r+Z^(2r)), in the basis (Z-1)^k.
    r = len(row) // 3
    coeff = [row[j] - row[2*r+j % r] for j in range(2*r)]
    shifted = [sum(coeff[j] * comb(j, k) for j in range(k, 2*r))
               for k in range(2*r)]
    return min(2*r * order3(c) + k for k, c in enumerate(shifted) if c)


def read(file):
    lines = file.read().splitlines()
    assert lines[0].startswith("Imaginary period [")
    assert lines[1] == "Rounded 13824, nonzero 10648"
    assert len(lines) == 7
    edges = [451668, 1617224, 5697288, 19821036, 68242508]
    rows = []
    for i, line in enumerate(lines[2:]):
        q, units, steps, *row = map(int, line.split())
        assert (q, units, steps) == (3**(i+1), 2*3**i*15120, edges[i])
        assert len(row) == 3**i and sum(row) == 0
        rows.append(row)
    assert rows[:3] == [[0], [192, -384, 192],
                        [-520, 896, -520, 744, -448, -224, -224, -448, 744]]
    # The unramified Euler coefficient at 3 of A is zero.
    for i in range(2, len(rows)):
        r = 3**(i-1)
        assert [sum(rows[i][j::r]) for j in range(r)] == [-x for x in rows[i-2]]*3
    return [valuation(row) for row in rows[1:]]


def main():
    with open(sys.argv[1], encoding="ascii") as file:
        vals = read(file)
    assert vals == [4, 4, 10, 22]
    print("primitive orders", *vals)
    w = [0] + [v-1 for v in vals[:3]]
    index = discriminant = local = analytic = 0
    print("layer  W  index  local  length")
    for m in range(1, 101):
        if m >= 4:
            assert w[m-2] < 3**(m-2)
            w.append(phi(m-1)+w[m-2])
            assert w[m] < 3**(m-1) < phi(m)
        if m <= len(vals):
            assert w[m]+1 == vals[m-1]
        index += 3**(m-1)-1
        discriminant += (m+1)*phi(m)
        local += w[m]-m*phi(m)+(m*phi(m)-3**(m-1))
        analytic += w[m]+1-(m+1)*phi(m)//2+phi(m)//2
        length = analytic+discriminant//2-(3**m-1)//2-2*m
        assert length == index+local == sum(w[:m+1])-m and length % 2 == 0
        if m <= 10:
            print(m, w[m], index, local, length)


if __name__ == "__main__":
    main()
