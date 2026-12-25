"""The conductor-19 calculation for the twist by 4937."""
from contextlib import chdir
from math import comb, gcd, isqrt, prod
from itertools import permutations
from pathlib import Path
from runpy import run_path

here = Path(__file__).resolve().parent
tools = run_path(str(here / "prime-selmer.py"))
with chdir(here):
    edge = tools["read_table"]()
period = tools["backward_symbol"]
d, q = 4937, 19


def chi(x):
    return (pow(x, (d-1)//2, d)+1) % d - 1


def sums(t):
    n = 1 if t == 1 else 9
    log = {pow(2, j, t): j % n for j in range(max(1, t-1))}
    assert len(log) == max(1, t-1)
    m = d*t
    w = [chi(u) for u in range(d)]
    z = [0]*n
    for x in range(1, (m+1)//2):
        if gcd(x, m) == 1:
            z[log[x % t]] += w[x % d]*period(x, m, edge)
    return z


def norm(z, n):
    # Multiplication modulo Phi_n, n a power of three.
    r = n//3
    columns = []
    for j in range(2*r):
        a = [0]*n
        for k, value in enumerate(z):
            a[(j+k) % n] += value
        columns.append([a[i]-a[2*r+i % r] for i in range(2*r)])
    out = 0
    for g in permutations(range(2*r)):
        s = sum(g[i] > g[j] for i in range(2*r) for j in range(i+1, 2*r))
        out += (-1)**s * prod(col[g[j]] for j, col in enumerate(columns))
    return out


assert all(d % k for k in range(2, 71))
assert d % 8 == 1 and chi(7) == chi(q) == 1
assert chi(5) == chi(17) == -1 and chi(19040) == 1
assert all(pow(t, 6, q) != 1 for t in (2, 5, 17, d))
assert pow(7, 6, q) == 1 and pow(7, 2, q) != 1
assert 1 + sum((pow(x*(x-10*d)*(x-17*d), 9, 19)+1) % 19
               for x in range(19)) == 16
a = sums(1)
b = sums(q)
c = [sum(b[i::3]) for i in range(3)]

assert a == [144] and b == [56,-70,129,-87,232,-87,129,-70,56] and c == [98,92,98]
assert norm(b, 3) == 36 and norm(b, 9) == (3*449*6317)**2 == 72403063982001
assert [sum(comb(i, j)*z for i, z in enumerate(b)) for j in range(3)] == [288,1152,2423]
print("Rational, order nine and cubic half sums", a, b, c)
print("Norms", norm(b, 3), norm(b, 9))
for l, tr in ((449,346), (6317,5117)):
    assert l % 9 == 8 and all(l % k for k in range(2, isqrt(l)+1))
    traces = []
    for t in range(l):
        if (t**3 - 3*t + 1) % l:
            continue
        assert pow(t*t-4, (l-1)//2, l) == l-1
        # Remainder upon division by X^2 - t X + 1.
        u, v = 0, 0
        for z in b[::-1]:
            u, v = (z-v) % l, (u+t*v) % l
        if not u and not v:
            traces.append(t)
    assert traces == [tr]
    print("Unique trace for coefficient prime", l, tr)
assert 144*16//64 == 36
assert 36*norm(b, 3)//4 == 18**2
assert 18**2 * norm(b, 9) == 153161982**2 == 23458592730168324
print("Predicted square roots of Sha orders", 6, 18, 153161982)
