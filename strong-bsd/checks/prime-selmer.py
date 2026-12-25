"""Independent checks for prime-selmer.csv, with an optional PARI trace check."""
import argparse
import csv
import hashlib
import math
from functools import lru_cache
from pathlib import Path

N = 19040
factors = (32, 5, 7, 17)
digest = "b81c2222a5ec9fe43b28aae3220315f110a05e41bc112d57373ce87c2dfec76e"


def require(test, detail):
    if not test:
        raise ValueError(detail)


def sieve(n):
    flag = bytearray(b"\1") * (n + 1)
    flag[0:2] = b"\0\0"
    for i in range(2, math.isqrt(n) + 1):
        if flag[i]:
            flag[i*i:n+1:i] = bytes(n // i - i + 1)
    return flag


def divisors(n):
    for i in range(2, math.isqrt(n) + 1):
        if n % i == 0:
            yield i
            while n % i == 0:
                n //= i
    if n > 1:
        yield n


def read_table():
    raw = Path("cassels-period-table.txt").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == digest, "different period table")
    table = {}
    for line in raw.splitlines():
        c, d, value = map(int, line.split())
        require(math.gcd(c, d, N) == 1 and c % 2 and d % 2, (c, d))
        # Record a line in each local projective space. Evaluate the second
        # coordinate only in the chart where the first coordinate is a unit.
        key = tuple(d * pow(c, -1, m) % m if c % m else None for m in factors)
        require(key not in table, ("duplicate", key))
        table[key] = value
    require(len(table) == 13824, "table size")

    @lru_cache(maxsize=100000)
    def edge(c, d):
        key = tuple(d * pow(c, -1, m) % m if c % m else None for m in factors)
        return table[key]

    return edge


def backward_symbol(a, b, edge):
    """Walk from a/b back to an integer, using the smaller odd neighbor."""
    total = 0
    while b > 1:
        d = pow(a, -1, b)
        if d % 2 == 0:
            d = b - d
            c = (a*d + 1) // b
        else:
            c = (a*d - 1) // b
        require(0 < d < b and d % 2 and abs(a*d - b*c) == 1, (a, b, c, d))
        total += edge(b % N, d % N)
        a, b = c, d
    # All integer endpoints have the same primitive.
    return total


def sample(p, q, g, trace, residue, edge):
    # Count affine points directly and recompute all three moments on the
    # full set of residues, without folding by conjugation or character class.
    require(-sum((pow(x*(x-10)*(x-17), (q-1)//2, q) + 1) % q - 1
                 for x in range(q)) == trace, ("trace", p))
    mass = first = second = 0
    for j in range(q-1):
        a = pow(g, j, q)
        value = backward_symbol(a, q, edge)
        mass += value
        first += j * value
        second += math.comb(j, 2) * value
    require((mass, first % p, second % p) == (0, 0, residue), ("moments", p))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pari", action="store_true", help="check every trace with cypari2")
    parser.add_argument("--sample", type=int, default=101,
                        help="check all symbols through this p (default 101)")
    parser.add_argument("--limit", type=int, default=100000,
                        help="upper prime bound of a complete prefix")
    parser.add_argument("csv", nargs="?", default="prime-selmer.csv")
    args = parser.parse_args()
    require(3 <= args.limit <= 100000, "limit")
    with open(args.csv, newline="", encoding="ascii") as data:
        records = csv.reader(data)
        require(next(records) == ["p", "q", "g", "trace", "quadratic"], "header")
        rows = [tuple(map(int, fields)) for fields in records]
    require(rows and all(len(r) == 5 and 3 < r[1] <= 20000000 for r in rows), "records")
    largest = max(row[1] for row in rows)
    primes = sieve(max(largest, args.limit))
    expected = [p for p in range(3, args.limit + 1, 2) if primes[p]]
    require([r[0] for r in rows] == expected, "coverage/order")
    edge = read_table()
    if args.pari:
        from cypari2 import Pari
        pari = Pari()
        curve = pari.ellinit([0, -27, 0, 170, 0])
    samples = 0
    for p, q, g, trace, residue in rows:
        require(primes[q] and (q - 1) % p == 0 and N % q, ("auxiliary", p))
        require(1 < g < q and all(pow(g, (q-1)//d, q) != 1 for d in divisors(q-1)),
                ("generator", p))
        require(trace*trace <= 4*q and (q+1-trace) % 4 == 0 and (q+1-trace) % p,
                ("local order", p))
        require(0 < residue < p, ("residue", p))
        if args.pari:
            require(int(curve.ellap(q)) == trace, ("PARI trace", p))
        if p <= args.sample:
            sample(p, q, g, trace, residue, edge)
            samples += 1
    print("odd primes", len(rows), "largest p", expected[-1], "largest q", largest)
    print("paths after folding", sum((row[1]-1)//2 for row in rows))
    print("independent full sums", samples, "PARI traces", len(rows) if args.pari else 0)


if __name__ == "__main__":
    main()
