"""Check the calibration and cyclotomic coefficient in tame-transfer.md."""
import math
import os
from pathlib import Path
from runpy import run_path


def leg(x, q):
    v = pow(x, (q - 1) // 2, q)
    return -1 if v == q - 1 else v


def main():
    root = Path(__file__).resolve().parent
    os.chdir(root)
    library = run_path('prime-selmer.py')
    edge = library['read_table']()

    def symbol(a, b):
        return library['backward_symbol'](a, b, edge)

    p, d = 11, 13 * 61
    assert d % p == 1 and math.gcd(19040, d*p) == 1
    trace = -sum(leg(x*(x-10)*(x-17), p) for x in range(p))
    assert trace == -4
    assert pow(p, 2, 23) != 1
    assert -sum(leg(x*(x-10*d)*(x-17*d), 23) for x in range(23)) == 8
    assert len({pow(2, j, p*p) for j in range(110)}) == 110
    half = [0] * p
    for i in range(55):
        half[i % p] += symbol(pow(2, i, p*p), p*p)
    assert half == [6, 0, 2, -1, -8, -1, 2, 0, 6, -3, -3]
    moments = [sum(2*math.comb(i, j)*x for i, x in enumerate(half)) % p
               for j in range(3)]
    assert moments == [0, 0, 1]
    calibration = sum(leg(a, 13)*leg(a, 61)*symbol(a, d)
                      for a in range(1, d) if math.gcd(a, d) == 1)
    assert calibration == 128
    print('a_11', trace, 'half sums', half)
    print('full coefficients mod 11', moments, 'calibration', calibration)


if __name__ == '__main__':
    main()
