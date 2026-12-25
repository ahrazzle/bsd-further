#!/usr/bin/env python3
"""Local and interval checks for the common-squareclass pencil pair.

Uses cypari2 for Tate reductions, local traces at bad primes, root numbers
and torsion. Central intervals below use integer bounds and point counts.
"""
from fractions import Fraction as F
from math import factorial, gcd, isqrt, prod
from cypari2 import Pari

S = (2, 5, 7, 17)
LOCAL = {
    1: (19040, 16, [0, -1, -1, -1]),
    10: (190400, 64, [0, 0, 1, 1]),
    17: (323680, 32, [0, 1, 1, 0]),
}
P = Pari()
P("default(nbthreads,1)")
P.allocatemem(64 << 20,512 << 20,silent=True)
K = 10**24


def ceil_div(a, b):
    return -((-a)//b)


def atan_series(d, n):
    return sum(F((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(n))


def pi_interval():
    # Machin's identity and alternating bounds.
    lo = 16*atan_series(5, 20)-4*atan_series(239, 7)
    hi = 16*atan_series(5, 21)-4*atan_series(239, 6)
    assert lo < hi < lo+F(1, K)
    return lo, hi


def root_interval(n):
    a = isqrt(n*K*K)
    return F(a, K), F(a+1, K)


def period(d):
    # Full period, with AGM arithmetic and geometric sequences enclosing the mean.
    lo, hi = pi_interval()
    a, b = root_interval(17*d)[1], root_interval(7*d)[1]
    c, e = root_interval(17*d)[0], root_interval(7*d)[0]
    for _ in range(8):
        a, b = (a+b)/2, F(isqrt(int(a*b*K*K))+1, K)
        c, e = (c+e)/2, F(isqrt(int(c*e*K*K)), K)
    return 2*lo/a, 2*hi/e


def q_interval(N):
    lo, hi = pi_interval()
    a, b = root_interval(N)
    u, v = 2*lo/b, 2*hi/a
    assert 0 < u < v < 1
    l = sum((-v)**j/factorial(j) for j in range(16))
    h = sum((-u)**j/factorial(j) for j in range(17))
    return int(l*K), int(h*K)+1


def traces(d, N):
    loc = dict(zip(S, LOCAL[d][2]))
    spf = list(range(N+1))
    a = [0, 1]+[0]*(N-1)
    for n in range(2, N+1):
        if spf[n] == n:
            for k in range(n*n, N+1, n):
                if spf[k] == k:
                    spf[k] = n
            if n in loc:
                a[n] = loc[n]
            else:
                q = [-1]*n
                q[0] = 0
                for i in range(1, (n+1)//2):
                    q[i*i % n] = 1
                a[n] = -sum(q[x*(x-10*d)*(x-17*d) % n] for x in range(n))
        else:
            p = spf[n]
            m = n//p
            a[n] = a[p]*a[m]
            if p not in loc and not m % p:
                a[n] -= p*a[m//p]
        assert abs(a[n]) <= 2*n
    return a


def central(d, count=2800):
    l, h = q_interval(LOCAL[d][0])
    assert 0 < l < h < K
    a = traces(d, count)
    low = high = 0
    t = u = K
    for n in range(1, count+1):
        t, u = (t*l)//K, ceil_div(u*h, K)
        low += 2*min(a[n]*t, a[n]*u)//n
        high += ceil_div(2*max(a[n]*t, a[n]*u), n)
    # 4 q^(count+1)/(1-q) bounds the omitted tail.
    tail = F(4*u*h, K*(K-h))
    return F(low, K)-tail, F(high, K)+tail


def local():
    ratios = {}
    for d, (N, c, ap) in LOCAL.items():
        E = P.ellinit([0, -27*d, 0, 170*d*d, 0])
        data = E.ellglobalred()
        assert int(data[0]) == N and int(data[1][0]) == 1
        assert int(data[2]) == c
        assert int(E.ellrootno()) == 1 and int(E.elltors()[0]) == 4
        assert [int(E.ellap(p)) for p in S] == ap
        ratios[d] = prod(1-F(x, p) for p, x in zip(S, ap))
        print(f"d={d}, conductor={N}, c={c}, D_S={ratios[d]}")
    assert ratios[1]/ratios[10] == F(9, 5)
    assert ratios[17]/ratios[10] == F(17, 20)
    return ratios


def intervals(ratios):
    bounds = {}
    for d, desired, l, h in [(10, 1, 23770463733, 23770463735),
                              (17, 4, 36462226904, 36462226906)]:
        low, high = bounds[d] = central(d)
        assert F(l, 10**10) < low <= high < F(h, 10**10)
        w0, w1 = period(d)
        c = LOCAL[d][1]
        f0, f1 = 16*low/(c*w1), 16*high/(c*w0)
        assert desired-F(1, 10**9) < f0 <= f1 < desired+F(1, 10**9)
        print(f"d={d}, L in ({l/1e10:.10f}, {h/1e10:.10f}), "
              f"16L/(c Ω) within 10^-9 of {desired}")
    lo = bounds[17][0]/bounds[10][1]*ratios[17]/ratios[10]
    hi = bounds[17][1]/bounds[10][0]*ratios[17]/ratios[10]
    assert F(13038, 10000) < lo <= hi < F(13039, 10000)
    print("rank-zero pair short ratio in (1.3038, 1.3039)")


def exact_local():
    count = 0
    for p in (3, 11, 13, 19, 23, 29, 31, 37):
        symbols = [0]+[1 if pow(x, (p-1)//2, p) == 1 else -1 for x in range(1, p)]
        syms = [symbols[x*(x-10)*(x-17) % p] for x in range(p)]+[0]
        assert syms.count(0) == 4
        a = -sum(syms)
        B, u, l = F(p+1, p), F(a, p), F(1, p)
        num = [F(0)]*9
        for sign in (-1, 1):
            I = F(syms.count(sign), p)+F(4, 2*p)
            assert I == (B-sign*u)/2
            # Coefficients of P_sign(q)^(-1).
            h = [F(1), sign*u]
            for k in range(2, 9):
                h.append(sign*u*h[-1]-l*h[-2])
            assert I/(1-sign*u+l) == F(1, 2)
            for i, t in enumerate(h):
                num[i] += I**2*t
        den = (B*B+u*u)/2
        assert num[0] == den
        norm = [x/den for x in num]
        pol = [F(1), F(0), 2*l-u*u, F(0), l*l]
        for k in range(9):
            z = sum(a*norm[k-i] for i, a in enumerate(pol) if i <= k)
            v = {0: F(1), 1: -2*B*u*u/(B*B+u*u), 2: l}.get(k, F(0))
            assert z == v
            count += 1
    print(f"{count} exact normalized Euler coefficients")


def finite():
    # Explicit A_d numerator at a small cutoff, displaying all branch terms.
    X = 512
    primes = [p for p in range(2, X+1) if p not in S and
              all(p % k for k in range(2, isqrt(p)+1))]
    ds = sorted(prod(p for j, p in enumerate(S) if mask >> j & 1)
                for mask in range(16))
    def label(d):
        return tuple(pow(d, (p-1)//2, p) for p in primes)
    assert len({label(d) for d in ds}) == len(ds)
    entries = []
    for y in range(1, 11):
        for x in range(-10, 11):
            z = x*y*(x-10*y)*(x-17*y)
            if z <= 0 or gcd(x, y) != 1:
                continue
            # Force saturation of each odd prime divisor outside S.
            u = z
            for p in primes:
                while u % (p*p) == 0:
                    u //= p*p
                if u % p == 0:
                    break
            else:
                for p in S:
                    while u % p == 0:
                        u //= p
                if u == 1:
                    d, = [d for d in ds if z % d == 0 and isqrt(z//d)**2 == z//d]
                    entries.append((d, F(1)))
    for d in ds:
        entries.extend([(d, F(1, 2))]*4)
    for d in ds:
        left = sum(u*v for d1, u in entries if d1 == d
                   for d2, v in entries if label(d1) == label(d2))
        right = sum(u for d1, u in entries if d1 == d)**2
        assert left == right
        if d in (10, 17):
            assert right == 4
    print(f"{len(ds)} distinct sign vectors, {len(entries)-4*len(ds)} "
          "ordinary test rays, 64 branch marks")


if __name__ == "__main__":
    intervals(local())
    exact_local()
    finite()
