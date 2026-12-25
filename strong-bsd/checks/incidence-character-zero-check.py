"""Exact finite checks for the quadratic-character average and the companion constant."""
from fractions import Fraction as Q
from math import isqrt, prod


def primes(bound):
    return [p for p in range(2, bound + 1) if all(p % j for j in range(2, isqrt(p) + 1))]


def legendre(n, p):
    a = pow(n, (p - 1) // 2, p)
    return -1 if a == p - 1 else a


def square_class(d):
    # The test curve x^3-x+1 has S = {2,3,23}. The first two signs give units mod 8.
    return ((d % 4 == 3) + 2 * (d % 8 in (3, 5))
            + 4 * (legendre(d, 3) < 0) + 8 * (legendre(d, 23) < 0))


def binary_rank(cols):
    base = {}
    for x in cols:
        while x:
            k = x.bit_length()
            if k not in base:
                base[k] = x
                break
            x ^= base[k]
    return len(base)


def smallest_classes():
    m = {}
    for d in range(1, 8 * 3 * 23 + 1):
        if all(d % p for p in (2, 3, 23)):
            m.setdefault(square_class(d), d)
    assert len(m) == 16
    return m


def groups():
    m = smallest_classes()
    for x, expected in ((200, 0), (500, 2), (1000, 4), (2000, 3), (4000, 3),
                        (10000, 1), (20000, 1), (50000, 0), (100000, 0)):
        ps = [p for p in primes(x) if p not in (2, 3, 23)]
        allowed = [p for p in ps if p * m[square_class(p)] <= x]
        selected = {d: 0 for d in range(1, x+1)
                    if d % 2 and d % 3 and d % 23 and not square_class(d)}
        for i, p in enumerate(ps):
            for d in range(p*p, x+1, p*p):
                selected.pop(d, None)
            for d in range(p, x+1, p):
                if d in selected:
                    selected[d] |= 1 << i
        mask = sum(1 << i for i, p in enumerate(ps) if p * m[square_class(p)] <= x)
        assert all((v & mask) == v for v in selected.values())
        diff = len(allowed) - binary_rank(map(square_class, allowed)) - binary_rank(selected.values())
        assert diff == expected
    print("9 generated kernel rank differences checked")


def weight(p):
    b = 1 + sum((x**3 - x + 1) % p == 0 for x in range(p))
    q = Q(1, p)
    return b * q / ((1 - q) * (1 + q)**2)


def symbols(d, n):
    ans = 1
    for p in primes(n):
        while n % p == 0:
            n //= p
            if p not in (2, 3, 23):
                ans *= legendre(d, p)
    return ans


def orthogonality():
    ps = [p for p in primes(43) if p not in (2, 3, 23)]
    weights = {p: weight(p) for p in ps}
    dlist = [(1, Q(1))]
    for p in ps:
        dlist += [(p * d, w * weights[p]) for d, w in dlist]
    z = prod(1 + weights[p] for p in ps)
    admissible = [(d, w) for d, w in dlist if not square_class(d)]
    for m in range(1, 101):
        left = sum(w * symbols(d, m) for d, w in admissible) / z
        right = sum(prod(1 + weights[p] * symbols(p, m)
                         * (-1)**((square_class(p) & i).bit_count())
                         for p in ps) for i in range(16)) / (16 * z)
        assert left == right
    print("100 exact character means checked")


def duplication():
    count = 0
    for p in primes(100):
        if p in (2, 3, 23):
            continue
        q = Q(1, p)
        w = weight(p)
        a = -sum(legendre(x**3 - x + 1, p) for x in range(p))
        omega = (1 + q - a * q) / (1 + q)**2

        def b(z):
            return 1 - q * omega - (1 - omega) * z

        def j(z):
            return (1 - q) * (1 + q)**2 * b(z) / ((1 - q * z) * (1 - q * z**2))

        for z in (q, q*q, Q(1, 2), Q(2, 3)):
            v = w * (1 - q) / b(z)
            mean = v + (1 / (1 - z) + b(-z) / b(z) / (1 + z)) / 2
            assert mean * b(z) * (1-z*z) == b(z*z) + w*(1-q)*(1-z*z)
            assert ((1 - z) * mean == j(z*z) / j(z) * (1-q*z**4) / (1-q*z)
                    * (1 + w*(1-q)*(1-z*z) / b(z*z)) / (1+z))
            count += 1
    print(count, "local duplications checked")


def companion():
    c = -3 * 15121
    s = (2, 3, 5, 7, 17, 19, 15121, 16673, 21727)
    x, y = Q(14159653083, 49), Q(1684917065275200, 343)
    assert y**2 == x**3 - 73*c*c*x + 72*c**3
    assert y.numerator == 2**6 * 3**2 * 5**2 * 17 * 19 * 16673 * 21727
    h = 2**(len(s)+1)
    k = prod(1 - Q(1,p) for p in s)
    partial = k**3 / h
    limit = 4096
    for p in primes(limit):
        if p in s:
            continue
        q = Q(1, p)
        a = -sum(legendre(x**3 - 73*c*c*x + 72*c**3, p) for x in range(p))
        v = (1-q)**3 * (1 + 3*q/(1+q)**2 + a*q*q/(1+q)**3)
        omega = (1+q-a*q)/(1+q)**2
        w = 4*q / ((1-q)*(1+q)**2)
        assert v == (1-q)**4 * (w + (1+q*(1-omega))/(1-q*q))
        partial *= v

    def exp_bounds(t):
        terms = [Q(1)]
        for k in range(1, 21):
            terms.append(terms[-1] * t / k)
        return sum(terms), sum(terms) + 2 * terms[-1] * t / 21

    # H_n - log(n) - 1/n <= Euler gamma <= H_n - log(n) for n=4096.
    prec = 10**10
    harmonic = Q(sum(prec // j for j in range(1, limit+1)), prec)
    log2 = sum(Q(2, (2*j+1)*3**(2*j+1)) for j in range(10))
    assert harmonic - 12*(log2+Q(1,10**9)) - Q(1,limit) > Q(577,1000)
    assert harmonic + Q(limit,prec) - 12*log2 < Q(578,1000)
    # At p>4096, |v-1| <= 2 p^{-3/2} + 12 p^{-2} < 1/10000.
    u = (Q(4,64)+Q(12,limit))*Q(10000,9999)
    lo = partial * exp_bounds(Q(4*577,1000))[0] * (1-u)
    hi = partial * exp_bounds(Q(4*578,1000))[1] / (1-u)
    assert Q(58739, 10**9) < lo < hi < Q(67523, 10**9)
    print("Companion constant C_* Z_infty is in", int(lo*10**9), int(hi*10**9)+1, "times 10^-9")


if __name__ == "__main__":
    groups()
    orthogonality()
    duplication()
    companion()
