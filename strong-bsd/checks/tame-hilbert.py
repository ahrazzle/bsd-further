"""Check the CM fields, local factors, and signed modular sums in tame-hilbert.md."""
import argparse
from itertools import permutations
from math import prod, isqrt
from pathlib import Path
from subprocess import run

HERE = Path(__file__).resolve().parent
PRIMES = (449, 6317)
T = 3*1303
N = 19040
D = 4937
# Base half sum, order-nine polynomial, square roots of norms at 3 and 9.
DATA = {
    -3: (4, [-1,-3,3,2,6,2,3,-3,-1], 4, 359),
    -1303: (144, [133,103,142,-11,130,-11,142,103,133], 72, 2368521),
    177: (16, [16,5,13,9,-54,9,13,5,16], 82, 199153),
    76877: (64, [-41,862,-409,210,-860,210,-409,862,-41], 1104, 3811040109),
    4937: (144, [56,-70,129,-87,232,-87,129,-70,56], 6, 8508999),
    19298733: (4096, [10889,4580,-10073,3136,7512,3136,-10073,4580,10889],
               12720, 9397930902189),
}


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def character(d, q):
    if q == 2:
        return (1,-1,-1,1)[d % 8 // 2]
    return (pow(d, (q-1)//2, q) + 1) % q - 1


def trace(q, d):
    return -character(d, q) * sum(character(x*(x-10)*(x-17), q) for x in range(q))


def degree(q):
    # Residue degree in H, including its three ramified rational primes.
    f = 1 if q == 19 else next(j for j in (1,3,9) if pow(q,j,19) in (1,18))
    return f * (2 if character(T,q) == -1 else 1)


def status(q, target):
    # Relative splitting for K (target) or K' (calibration). Remove the
    # common quadratic ramification above 3 in K via the other radicand.
    d = (-1303*D if q == 3 else -3*D) if target else -59
    return character(d,q)**degree(q)


def factors(q, p):
    f = degree(q)
    size = pow(q, f, p)
    if q == 2:
        return 1, 1
    t = trace(q, -1303 if q == 3 else -3)
    if N % q == 0:
        check(abs(t) == 1, q)
        return (size-t**f) % p, (size+t**f) % p
    a, b = 2, t
    for _ in range(f-1):
        a, b = b, t*b-q*a
    return (size+1-b) % p, (size+1+b) % p


def local():
    places = (2,3,5,7,17,19,59,1303,4937,*PRIMES)
    check(3*1303 == 3909 and D*T == 19298733, "radicands")
    check(all(d % 4 == 1 for d in (-3,-1303,-59,D,T)), "fundamental")
    for q in places:
        check(all(q % j for j in range(2, isqrt(q)+1)), q)
        f = degree(q)
        check(status(q, True) == int(q != D), ("K",q))
        check(status(q, False) == int(q != 59), ("K'",q))
        pairs = []
        for p in PRIMES:
            if q in PRIMES and q != p:
                continue
            pair = factors(q,p)
            check(all(pair), (q,p,pair))
            pairs.append(pair)
            if q != p:
                check(pow(q,f,p) not in (1,p-1), ("residue size",q,p))
        print(q, "degree", f, "local tests", pairs)
    for p, a, f in ((449,-10,6), (6317,-18,18)):
        check(trace(p,-3) == a and a % p and degree(p) == f, p)
        k = -1303*D if p == 449 else -3*D
        check(character(k,p) == character(-59,p) == 1, ("CM type",p))
        alpha = pow(a,f,p)
        check(alpha == {449:77, 6317:5083}[p] and alpha**2 % p != 1, (p,f))


def norm(z, n):
    # Determinant on the power basis, with X^n = 1 and
    # X^(2r) = -1-X^r modulo Phi_n, r=n/3.
    r = n//3
    cols = []
    for j in range(2*r):
        a = [0]*n
        for k, v in enumerate(z):
            a[(j+k) % n] += v
        cols.append([a[i]-a[2*r + i % r] for i in range(2*r)])
    out = 0
    for g in permutations(range(2*r)):
        inv = sum(g[i] > g[j] for i in range(2*r) for j in range(i+1,2*r))
        out += (-1)**inv * prod(c[g[j]] for j, c in enumerate(cols))
    return out


def check_values(lines=None):
    expected = []
    check(set(DATA) == {-3,-1303,3*59,1303*59,D,D*T}, "twists")
    for d, (b,z,x,y) in DATA.items():
        check(len(z) == 9 and sum(z) == b*(4-2*character(d,19)), d)
        check(norm(z,3) == x*x and norm(z,9) == y*y, d)
        expected.extend([[d,1,b], [d,19,*z]])
    if lines is not None:
        found = [list(map(int,line.split())) for line in lines
                 if line and line[0] in "-0123456789"]
        check(found == expected, found)
        print("All twelve exact sums match.")
    for p in PRIMES:
        lengths = []
        for d, (b,z,x,y) in DATA.items():
            m = b*x*x*y*y
            check(m > 0, d)
            v = 0
            while m % p == 0:
                m //= p
                v += 1
            check(v == (2 if d == D else 0), (p,d,v))
            lengths.append(v)
        print("Valuations at", p, lengths, "for", list(DATA))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--program", type=Path, help="recompute all paths using the C++ program")
    args = parser.parse_args()
    local()
    if args.program:
        res = run([str(args.program.resolve())], cwd=HERE, check=True, stdout=-1, text=True)
        check_values(res.stdout.splitlines())
    else:
        check_values()
        print("Recorded integers checked. Use --program to recompute the modular symbols.")


if __name__ == "__main__":
    main()
