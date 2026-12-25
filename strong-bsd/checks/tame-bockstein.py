"""Calibrate the tame rank-two form on y^2=x(x-10)(x-17), using prime-selmer.csv."""
import argparse
import csv
from fractions import Fraction
from math import isqrt
from pathlib import Path

points = ((1, 12), (8, 12))
sections = (
    ((0, 0), ((170, 2040), (Fraction(85, 4), Fraction(255, 8))),
     ((Fraction(169, 69359), Fraction(53, 13)), (Fraction(169, 19), Fraction(53, 251)))),
    ((10, 0), ((Fraction(160, 9), Fraction(-280, 27)), (45, -210)),
     ((Fraction(151, 18321), Fraction(37, 3)), (151, Fraction(37, 3671)))),
)


def require(test, detail):
    if not test:
        raise ValueError(detail)


def minus(P):
    return (P[0], -P[1]) if P else None


def plus(P, Q):
    """Rational group law, for the fixed data and small cross-checks."""
    if not P or not Q:
        return P or Q
    x, y = P
    r, s = Q
    if x == r:
        if y == -s:
            return None
        a = Fraction(3*x*x-54*x+170, 2*y)
    else:
        a = Fraction(y-s, x-r)
    u = a*a+27-x-r
    return u, a*(x-u)-y


def multiple(n, P):
    R = None
    while n:
        if n & 1:
            R = plus(R, P)
        n >>= 1
        if n:
            P = plus(P, P)
    return R


def d(P):
    b = P[0].denominator
    z = isqrt(b)
    require(b == z*z, b)
    return z


def check_sections():
    for S, Z, entries in sections:
        for i, P in enumerate(points):
            require(plus(S, minus(P)) == Z[i], (S, i))
            for j, Q in enumerate(points):
                X = plus(Q, Q)
                a = Fraction(d(plus(X, minus(S)))*d(Z[i]), d(plus(X, minus(Z[i])))*d(S))
                require(a == entries[i][j], (i, j, a))


def residue(x, q):
    return x.numerator*pow(x.denominator, -1, q) % q


def reduce_point(P, q):
    return tuple(residue(x, q) for x in P)


def vertical(x, Z, q):
    # First nonzero coefficient of x(Z)-x in the specified local parameter.
    a, b = Z
    if (a-x) % q:
        return (a-x) % q
    return 1 if b else pow(3*a*a-54*a+170, -1, q)


def line(U, slope, Z, q):
    x, y = U
    a, b = Z
    c = (b-y-slope*(a-x)) % q
    if c or not b:
        return c or 1
    inv = pow(2*b, -1, q)
    u = (3*a*a-54*a+170)*inv % q
    if (u-slope) % q:
        return (u-slope) % q
    v = (3*a-27-u*u)*inv % q
    return v or ((1-2*u*v)*inv % q)


def evaluate(X, h, Z1, Z2, q):
    """Rigidified section quotient f_{h,X}(Z1)/f_{h,X}(Z2)."""
    def step(U, V):
        if U is None or V is None:
            return U or V, 1, 1
        x, y = U
        a, b = V
        if x == a and (y+b) % q == 0:
            return None, vertical(x, Z1, q), vertical(x, Z2, q)
        if x == a:
            slope = (3*x*x-54*x+170)*pow(2*y, -1, q) % q
        else:
            slope = (b-y)*pow(a-x, -1, q) % q
        u = (slope*slope+27-x-a) % q
        W = u, (slope*(x-u)-y) % q
        return (W, line(U, slope, Z1, q)*vertical(u, Z2, q) % q,
                line(U, slope, Z2, q)*vertical(u, Z1, q) % q)

    U, num, den = X, 1, 1
    for bit in bin(h)[3:]:
        U, a, b = step(U, U)
        num, den = num*num*a % q, den*den*b % q
        if bit == '1':
            U, a, b = step(U, X)
            num, den = num*a % q, den*b % q
    require(U is None and num and den, (q, h, X))
    return num*pow(den, -1, q) % q


def torus(q, h, cross_check=False):
    entries = []
    for i, P in enumerate(points):
        for j, Q in enumerate(points):
            X = reduce_point(plus(Q, Q), q)
            choices = []
            for S, Z, table in sections:
                a = table[i][j]
                if a.numerator*a.denominator % q:
                    z1, z2 = reduce_point(Z[i], q), reduce_point(S, q)
                    require(X not in (z1, z2), (i, j, q))
                    f = evaluate(X, h, z1, z2, q)
                    choices.append(pow(residue(a, q), h, q)*f % q)
                    if not cross_check:
                        break
            require(choices, (i, j, q))
            if cross_check:
                Y = multiple(2*h, Q)
                via_d = Fraction(d(plus(Y, minus(plus(P, P)))), d(plus(Y, minus(P)))*d(plus(P, P)))
                entry = residue(via_d, q)
                require(all((t*t-entry*entry) % q == 0 for t in choices), (i, j, q, choices, entry))
            entries.append(choices[0])
    require((entries[1]**2-entries[2]**2) % q == 0, ("symmetry", q, entries))
    return entries


def check(p, q, g, trace, quadratic, direct=103):
    h = q+1-trace
    require(p > 2 and q > 3 and (q-1) % p == 0 and h % p, (p, q))
    t = torus(q, h, q <= direct)
    # Character data on the p classes. The class of g^i has the constant
    # power residue b^i. Sum the labels over this finite character table.
    m = (q-1)//p
    b = pow(g, m, q)
    require(b != 1 and pow(b, p, q) == 1, (q, g))
    labels = {pow(z, m, q): None for z in t}
    a = 1
    for i in range(p):
        if a in labels:
            labels[a] = i
        a = a*b % q
    require(a == 1 and None not in labels.values(), (p, q))
    scale = pow(2*h, -1, p)
    B = [labels[pow(z, m, q)]*scale % p for z in t]
    det = (B[0]*B[3]-B[1]*B[2]) % p
    require(B[1] == B[2] and det and (quadratic+2*h*det) % p == 0,
            (p, q, h, B, quadratic, det))
    return B


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", nargs="?", type=Path, default=Path("prime-selmer.csv"))
    parser.add_argument("--limit", type=int, default=100000)
    parser.add_argument("--direct", type=int, default=103)
    args = parser.parse_args()
    check_sections()
    n = direct = largest = 0
    with args.table.open(newline="") as fp:
        rows = csv.reader(fp)
        require(next(rows) == ["p", "q", "g", "trace", "quadratic"], "header")
        for row in rows:
            p, q, g, trace, quadratic = map(int, row)
            if p <= args.limit:
                B = check(p, q, g, trace, quadratic, args.direct)
                if p <= 13:
                    print("p,q,entries,coefficient", p, q, B, quadratic)
                n += 1
                direct += int(q <= args.direct)
                largest = max(largest, p)
    require(n > 0, "no rows")
    print("calibrations", n, "largest p", largest, "denominator cross-checks", direct)


if __name__ == "__main__":
    main()
