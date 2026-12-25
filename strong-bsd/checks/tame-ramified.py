"""Check the finite data of tame-ramified.md. Python 3.10+."""
import math
import os
from pathlib import Path
from runpy import run_path

D = 13 * 61
Q = 19
N = 19040


def leg(a, p):
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def eta(a):
    return leg(a, 13) * leg(a, 61)


def half_sums(period):
    log = {pow(2, j, Q): j % 3 for j in range(Q - 1)}
    assert len(log) == Q - 1
    for q, expected in [(1, [64]), (Q, [126, 132, 126])]:
        m = D * q
        values = [0] * len(expected)
        for a in range(1, (m + 1) // 2):
            if math.gcd(a, m) == 1:
                i = log[a % Q] if q == Q else 0
                values[i] += eta(a) * period(a, m)
        assert values == expected
        print('modulus', m, 'half sums', values)


def local_data():
    assert D == 793 and D % 8 == 1 and leg(D, 7) == 1
    assert eta(N) == 1 and eta(Q) == -1
    for p in (2, 3, 5, 7, 13, 17, 61):
        assert (pow(p, 6, Q) == 1) == (p == 7)
    for d, expected in [(1, 16), (D, 24)]:
        order = 1 + sum(1 for x in range(Q) for y in range(Q)
                        if (y*y - x*(x - 10*d)*(x - 17*d)) % Q == 0)
        assert order == expected
    h = {1, 7, 8}
    assert {min(pow(2, 3*i, Q), Q - pow(2, 3*i, Q)) for i in range(3)} == h
    signs = []
    for u in (1, 2, 4):
        r = [(u * a) % Q for a in h]
        signs.append(math.prod(1 if 4 * min(i, Q-i) < Q else -1 for i in r))
    assert signs == [1, -1, 1]
    print('Splitting, point counts and unit signatures pass.')


if __name__ == '__main__':
    local_data()
    root = Path(__file__).resolve().parent
    os.chdir(root)
    table = run_path('prime-selmer.py')
    edge = table['read_table']()
    half_sums(lambda a, b: table['backward_symbol'](a, b, edge))
