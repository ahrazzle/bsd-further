"""Integral tests for a two-variable Selmer presentation and a tame 3^4 x 3^4 example."""
import argparse
from math import comb
from pathlib import Path
import runpy

plane = runpy.run_path(str(Path(__file__).with_name("tame-plane.py")))
require = plane["require"]


def prediction(p, a, b, r):
    return sorted((a+b+1-2*j) for j in range(1, b+1)
                  for _ in range(r*(p-1)*p**(j-1)))


def check_count(p, a, b, r):
    # Independent count from successive p^i-torsion orders.
    count = 0
    prev = 1
    for i in range(1, a+1):
        order = p**(min(a, i)+min(b, i))
        count += (order-prev)//((p-1)*p**(i-1))
        prev = order
    total = sum(r*(a+b+1-2*j)*(p-1)*p**(j-1) for j in range(1, b+1))
    require(total == r*(count-a-b), (p, a, b, r))
    return count, total


def psmith(matrix, p, k):
    """Elementary divisors modulo p^k. Fail on any undetectable exponent."""
    m = p**k
    order = [p**i for i in range(k)]
    n = len(matrix)
    result = []
    for i in range(n):
        for v, t in enumerate(order):
            found = next(((a, b) for a in range(i, n) for b in range(i, n)
                          if matrix[a][b] % (t*p)), None)
            if found is not None:
                break
        else:
            raise ValueError("need greater precision")
        result.append(v)
        a, b = found
        matrix[i], matrix[a] = matrix[a], matrix[i]
        for row in matrix:
            row[i], row[b] = row[b], row[i]
        scale = pow(matrix[i][i]//t, -1, m)
        matrix[i] = [z*scale % m for z in matrix[i]]
        for j in range(i+1, n):
            s = matrix[j][i]//t
            matrix[j] = [(u-s*w) % m for u, w in zip(matrix[j], matrix[i])]
        # Entries in the rest of the pivot row are multiples of t. They can
        # be cleared by column additions without changing the lower square.
    return result


def presentation(p, a, b, r=2):
    m = p**(a+b+1)
    d = p**b-1
    c = [comb(p**b, i+1) % m for i in range(d)]
    nonsquare = next(t for t in range(2, p) if pow(t, (p-1)//2, p) == p-1)
    require(r in (2, 4), r)
    # Constant matrix, with two equal blocks coupled when r=4.
    A = [[0]*r for _ in range(r)]
    for j in range(0, r, 2):
        A[j][j+1], A[j+1][j] = nonsquare, 1
    if r == 4:
        A[0][2] = A[1][3] = 1
    B = [[1+3*i+2*j+i*j for j in range(r)] for i in range(r)]

    def x(v):
        return [[((z[i-1] if i else 0)-z[-1]*c[i]) % m for i in range(d)] for z in v]

    def action(v):
        # Multiply by x A(x) with A(x) = A + x B.
        u = x(v)
        w = x(u)
        return [[sum(A[i][j]*u[j][l]+B[i][j]*w[j][l] for j in range(r)) % m
                 for l in range(d)] for i in range(r)]

    def add(u, v):
        return [[(z+y) % m for z, y in zip(row1, row2)] for row1, row2 in zip(u, v)]

    columns = []
    for i in range(r):
        z = [[0]*d for _ in range(r)]
        z[i][0] = 1
        total = [[0]*d for _ in range(r)]
        for _ in range(p**a):
            total = add(total, z)
            z = add(z, action(z))
        for _ in range(d):
            columns.append([y for row in total for y in row])
            total = x(total)
    actual = psmith(columns, p, a+b+1)  # transpose has the same Smith factors
    require(actual == prediction(p, a, b, r), (p, a, b, r, actual))
    print("Smith p,a,b,rank,size,length", p, a, b, r, len(actual), sum(actual))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-paths", action="store_true", help="omit the conductor 501877 path sums")
    args = parser.parse_args()
    for p in (3, 5, 7, 11):
        for a in range(1, 31):
            for b in range(1, a+1):
                check_count(p, a, b, 2)
    for p, a, b, r in ((3, 1, 1, 2), (3, 4, 2, 2), (3, 3, 3, 2),
                       (3, 3, 2, 4), (5, 3, 2, 2), (7, 2, 1, 4)):
        presentation(p, a, b, r)
    require(163-1 == 2*81 and 3079-1 == 38*81, "prime parts")
    require(check_count(3, 4, 4, 2) == (160, 304), "large example")
    if not args.skip_paths:
        edge = plane["tools"]["read_table"]()
        total = plane["check"](3, 163, 2, 3079, 6, (2, 1, 1), edge)
        require(total == 568822500, "first plane")


if __name__ == "__main__":
    main()
