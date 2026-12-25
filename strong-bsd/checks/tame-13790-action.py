"""Compute the 11-primary actions from the tame-13790.cc coefficient rows."""
import argparse
from math import comb, isqrt
from pathlib import Path
from subprocess import check_output

ROWS = {
    23: (
        223, 279, 415, -390, -346, -390, 415, 279, 223, -717, -717,
    ),
    727: (
        429, 1021, 156, -346, -1813, -306, -420, 328, 1062, 641, -122,
        -1629, 930, -640, -414, 484, -343, -1226, 148, -65, -934, 1161,
        -1334, -1050, -1334, 1161, -934, -65, 148, -1226, -343, 484, -414,
        -640, 930, -1629, -122, 641, 1062, 328, -420, -306, -1813, -346,
        156, 1021, 429, -511, -90, -166, -313, 409, 1445, 112, -33,
        667, 745, -465, 1925, 227, -1912, 493, -31, -547, -84, 2674,
        -393, -1936, 1110, -922, -1843, -33, 800, -1657, 30, 878, -1253,
        63, -425, 95, -101, 762, 202, -37, -37, 202, 762, -101,
        95, -425, 63, -1253, 878, 30, -1657, 800, -33, -1843, -922,
        1110, -1936, -393, 2674, -84, -547, -31, 493, -1912, 227, 1925,
        -465, 745, 667, -33, 112, 1445, 409, -313, -166, -90, -511,
    ),
}


def trace(q):
    return -sum((1+pow(x*x+4*(x**3+x*x-5273441733*x-147399479888563),
                         (q-1)//2, q)) % q-1 for x in range(q))


def symmetric_value(s, row, modulus):
    a,b,total = 2,2+s,0
    for value in row:
        total = (total+a*value) % modulus
        a,b = b,((2+s)*b-a) % modulus
    return total*pow(2,-1,modulus) % modulus


def test(q, moment, quotient, eigenvalues):
    p = 11
    row = ROWS[q]
    n = len(row)
    assert n in (p,p*p) and (q-1) % n == 0 and (q-1) % (n*p)
    assert all(q % j for j in range(2,isqrt(q)+1))
    assert len({pow(5,j,q) for j in range(q-1)}) == q-1
    a = trace(q)
    assert (q+1-a) % p and sum(row) == (a-2)*242
    assert [sum(comb(j,k)*w for j,w in enumerate(row)) % p
            for k in range(3)] == [0,0,moment]
    shift = next(j for j in range(q-1) if (13790*pow(5,j,q)+1) % q == 0)
    assert all(w == row[(shift-j) % n] for j,w in enumerate(row))
    # The constant coefficient of the prepared polynomial needs two extra digits.
    assert [z for z in range(n) if not symmetric_value(p*p*z,row,p*p*n)] == [quotient]
    solutions = [1+p*z for z in range(n) if (z*z-quotient*(1+p*z)) % n == 0]
    assert solutions == eigenvalues and (solutions[0]-solutions[1]) % (p*p)
    assert solutions[0]*solutions[1] % (p*n) == 1
    for x in solutions:
        assert pow(x,n,p*n) == 1 and pow(x,n//p,p*n) != 1
    print("prime",q,"trace",a,"mass",sum(row),"quadratic",moment,
          "s/121",quotient,"action",solutions,"modulo",p*n)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--program",type=Path,help="recompute using a built tame-13790.cc")
    args = parser.parse_args()
    if args.program:
        lines = check_output([str(args.program.resolve())],text=True).splitlines()
        found = {int(t[3]):tuple(map(int,t[4:])) for t in map(str.split,lines)
                 if t[:3] == ["tame","coefficients","at"]}
        assert found == ROWS
    test(23,6,1,[12,111])
    test(727,3,113,[430,1266])
