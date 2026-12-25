"""Check the four sets of character sums, growth laws and index formulas."""
from math import comb
import sys


def phi(i):
    return 2*3**(i-1) if i else 1


def ord3(x):
    assert x
    n = 0
    while x % 3 == 0:
        n += 1
        x //= 3
    return n


def primitive(row):
    r = len(row)//3
    co = [row[j]-row[2*r + j % r] for j in range(2*r)]
    h = [sum(comb(j, k)*co[j] for j in range(k, 2*r)) for k in range(2*r)]
    return min((k+2*r*ord3(b) for k, b in enumerate(h) if b), default=None)


def norm(row):
    # Determinant of multiplication in the cyclotomic power basis.
    r = len(row)//3
    a = []
    for _ in range(2*r):
        a.append([row[j]-row[2*r+j % r] for j in range(2*r)])
        row = row[-1:]+row[:-1]
    prev = sign = 1
    for k in range(2*r-1):
        if not a[k][k]:
            j = next(j for j in range(k+1, 2*r) if a[j][k])
            a[k], a[j] = a[j], a[k]
            sign *= -1
        for i in range(k+1, 2*r):
            for j in range(k+1, 2*r):
                b = a[k][k]*a[i][j]-a[i][k]*a[k][j]
                assert b % prev == 0
                a[i][j] = b//prev
        prev = a[k][k]
    return sign*a[-1][-1]


def read(path):
    with open(path, encoding="ascii") as file:
        lines = file.read().splitlines()
    assert len(lines) == 22 and lines[10].startswith("Imaginary period [")
    assert lines[11] == "Rounded 13824, nonzero 10648"
    rows = {d: [] for d in (1, 15121, -3, -45363)}
    for line in lines[:10]+lines[12:]:
        d, q, units, steps, *row = map(int, line.split())
        i = len(rows[d])
        big = abs(d) > 3
        assert q == 3**(i+1) and len(row) == 3**i
        assert units == 2*3**i*(15120 if big else 1)
        edges = [451668, 1617224, 5697288, 19821036, 68242508] if big else [1, 7, 39, 181, 775]
        assert steps == edges[i]
        if i >= 2:
            h = 3**(i-1)
            assert [sum(row[j::h]) for j in range(h)] == [-x for x in rows[d][i-2]]*3
        rows[d].append(row)
    assert [rows[d][0][0] for d in rows] == [0, -2304, 8, 0]
    assert rows[-3][1] == [0, 0, 0]
    assert rows[1][1] == [4, -8, 4]
    assert norm(rows[1][1]) == 144 and norm(rows[1][2]) == 5184
    assert norm(rows[15121][1]) == 20736 and norm(rows[-45363][1]) == 331776
    assert norm(rows[-3][2]) == 9000000
    assert norm(rows[1][3]) == 2**18 * 3**8 * 732239**2
    assert norm(rows[15121][2]) == 2**18 * 3**12 * 37**2
    vals = {d: [None]+[primitive(row) for row in data[1:]] for d, data in rows.items()}
    assert [v[1:] for v in vals.values()] == [[2, 4, 8, 22], [4, 12, 12, 32],
                                             [None, 2, 10, 20], [4, 4, 10, 22]]
    return vals


def main():
    vals = read(sys.argv[1])
    lengths = {1: 0, 15121: 2, -3: 0, -45363: 0}
    print("m  E  A  C  B  total")
    for m in range(101):
        for d, v in vals.items():
            if m >= 5:
                assert v[m-2] < phi(m-2)
                v.append(phi(m-1)+v[m-2])
                assert v[m] < 3**(m-1)
            if m and v[m] is not None:
                lengths[d] += v[m] - (0 if d == 15121 else 2)
            # Retain precisely the nonzero blocks of the local pairing.
            keep = [i for i in range(m+1)
                    if (i or d in (-3, 15121)) and (d != -3 or i != 1)]
            index = sum((len(keep)-1-j)*phi(i) for j, i in enumerate(keep))
            pairing = 2 if d == 15121 else 0
            pairing += sum(v[i]-(d in (1, -45363))-3**(i-1) for i in keep if i)
            assert index+pairing == lengths[d] and lengths[d] % 2 == 0
        if m <= 9:
            print(m, *lengths.values(), sum(lengths.values()))


if __name__ == "__main__":
    main()
