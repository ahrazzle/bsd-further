"""Supersingular witnesses for CM orbits at conductor 389. See dyadic-graph.md."""
from subprocess import run
from math import isqrt
from functools import lru_cache
import sys

N = 389
ROOT = (0, 1, 0)
MOD = 1 << 45
LINES = ((1, 0), (1, 1), (0, 1))


def mult(m, n):
    a, b, c, d = m
    e, f, g, h = n
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def frame(v):
    b, x, y = v
    return (x, 0, y, 1 << b) if x == 1 else (x, -(1 << b), 1, 0)


def line(x, y, m):
    z = pow(x if x % 2 else y, -1, m)
    return x*z % m, y*z % m


def act(m, z):
    x, y = (z, 1) if z != N else (1, 0)
    a, b, c, d = m
    v = (c*x + d*y) % N
    return (a*x + b*y) * pow(v, -1, N) % N if v else N


def children(v):
    b, x, y = v
    if not b:
        return [(1, 1, 0), (1, 1, 1), (1, 0, 1)]
    if x == 1:
        return [(b+1, 1, y+j) for j in (0, 1 << b)]
    return [(b+1, x+j, 1) for j in (0, 1 << b)]


class Graph:
    def __init__(self, r):
        assert r >= 7 and r % 4 == 3 and all(r % d for d in range(2, isqrt(r)+1))
        self.r = r
        beta = 0 if r % 8 == 7 else 2
        alpha = 1
        for j in range(3, 45):
            if (alpha*alpha + beta*beta+r) >> j & 1:
                alpha += 1 << (j-1)
        assert (alpha*alpha + beta*beta+r) % MOD == 0
        self.alpha, self.beta = alpha, beta
        self.norms = {}
        self.reps = [ROOT]
        for v in self.reps:
            for w in children(v):
                if self.lookup(w) is None:
                    self.reps.append(w)
        self.units = [list(self.maps(v, v, 1)) for v in self.reps]
        # Each list gives representatives modulo the two scalar signs.
        self.repr = []
        self.vertices = []
        for i, group in enumerate(self.units):
            ids = {}
            row = []
            for z in range(N+1):
                h = min(act(m, z) for m in group)
                if h not in ids:
                    ids[h] = len(self.vertices)
                    self.vertices.append((i, h))
                row.append(ids[h])
            self.repr.append(row)
        assert sum(6//len(g) for g in self.units)*2 == r-1
        self.arrows = [self.tangent(v) for v in self.reps]

    def quaternions(self, norm):
        if norm in self.norms:
            return self.norms[norm]
        result = []
        r, h, k = self.r, self.alpha, self.beta
        for C in range(isqrt(4*norm//r)+1):
            bound = isqrt(4*norm//r-C*C)
            for D in range(-bound if C else 0, bound+1):
                left = 4*norm-r*(C*C+D*D)
                for A in range(C % 2, isqrt(left)+1, 2):
                    B = isqrt(left-A*A)
                    if B*B+A*A != left or (B-D) % 2:
                        continue
                    for a in ((A, -A) if A and (C or D) else (A,)):
                        for b in ((B, -B) if B and (C or D or a) else (B,)):
                            q = (a+C*h-D*k, -b+C*k+D*h, b+C*k+D*h, a-C*h+D*k)
                            assert all(x % 2 == 0 for x in q)
                            m = (a+115*b, C+115*D, -r*(C-115*D), a-115*b)
                            assert (m[0]*m[3]-m[1]*m[2]-4*norm) % N == 0
                            result.append((tuple(x//2 for x in q), m))
        self.norms[norm] = result
        return result

    def maps(self, source, target, degree, tangent=False):
        b, x, y = source
        c, u, v = target
        assert b+c < 32
        B, C = 1 << b, 1 << c
        for (a, t, w, d), m in self.quaternions(degree*B*C):
            if (a*v-w*u) % C or (t*v-d*u) % C:
                continue
            i, j = a*x+t*y, w*x+d*y
            if i % B == 0 and j % B == 0 and (i*v-j*u) % (B*C) == 0:
                if tangent:
                    x1, x2, y1, y2 = frame(target)
                    q = mult((y2, -x2, -y1, x1),
                             mult((a, t, w, d), frame(source)))
                    assert all(x % (B*C) == 0 for x in q)
                    yield m, tuple(x//(B*C) for x in q)
                else:
                    yield m

    def tangent(self, v):
        result = {}
        for i, w in enumerate(self.reps):
            for m, q in self.maps(v, w, 2, True):
                a, b, c, d = q
                assert (a*d-b*c-2) % (1 << 12) == 0
                kernel, = [l for l in LINES if (a*l[0]+b*l[1]) % 2 == 0
                           and (c*l[0]+d*l[1]) % 2 == 0]
                back, = set((x % 2, y % 2) for x, y in ((a, c), (b, d))
                            if (x | y) % 2)
                result[kernel] = i, m, q, back
        assert len(result) == 3
        return result

    def step(self, state, forward):
        i, z, back = state
        assert forward != back
        j, m, q, new_back = self.arrows[i][forward]
        return (j, act(m, z), new_back), q

    def descendant(self, state, x, y, k):
        for h in range(k, 0, -1):
            state, (a, b, c, d) = self.step(state, (x % 2, y % 2))
            x, y = (a*x+b*y)//2, (c*x+d*y)//2
            assert (x | y) % 2 == 1
            x, y = x % (1 << h), y % (1 << h)
        i, z, _ = state
        return self.repr[i][z]

    def lookup(self, w):
        for i, v in enumerate(self.reps):
            m = next(self.maps(w, v, 1), None)
            if m is not None:
                return i, m

    def edges(self, q):
        transitions = []
        for v in self.reps:
            row = []
            count = 0
            for i, w in enumerate(self.reps):
                maps = list(self.maps(v, w, q))
                n, rem = divmod(len(maps), len(self.units[i]))
                assert rem == 0
                count += n
                row.extend((i, m) for m in maps)
            assert count == q+1
            transitions.append(row)
        graph = []
        for i, z in self.vertices:
            counts = {}
            for j, m in transitions[i]:
                t = self.repr[j][act(m, z)]
                counts[t] = counts.get(t, 0) + 6//len(self.units[j])
            row = []
            for t, count in counts.items():
                assert count % 6 == 0
                row.extend([t]*(count//6))
            assert len(row) == q+1
            graph.append(row)
        return graph

    def labels(self, a):
        m = 1 << a
        t = -10*pow(17, -1, m) % m
        s = 0
        row = []
        for _ in range(m//2):
            v = self.descendant((0, 0, None), 1, s, a)
            if a <= 4:
                i, f = self.lookup((a, 1, s))
                assert v == self.repr[i][act(f, 0)]
            row.append(v)
            s = (s+t)*pow(1-s*t, -1, m) % m
        assert s == 0
        return row

    def frobenius(self):
        flips = []
        for b, x, y in self.reps:
            u = self.alpha*x+self.beta*y
            v = self.beta*x-self.alpha*y
            h = pow(u if u % 2 else v, -1, 1 << b)
            w = (b, u*h % (1 << b), v*h % (1 << b))
            flips.append(self.lookup(w))
        flip = []
        for i, z in self.vertices:
            j, m = flips[i]
            flip.append(self.repr[j][act(m, act((0, 1, -self.r, 0), z))])
        assert all(flip[t] == i for i, t in enumerate(flip))
        return flip


def eigenvector(graph, ell, sign, helper, tries=4):
    r = graph.r
    assert sign in (-1, 1) and 2 < ell < 10000 and ell != r
    assert all(ell % d for d in range(2, isqrt(ell)+1))
    trace = -sum((pow(4*x**3+4*x**2-8*x+1, (r-1)//2, r)+1) % r - 1
                 for x in range(r))
    assert (r+1-sign*trace) % ell == 0
    flip = graph.frobenius()
    matrices = [graph.edges(q) for q in (2, 3)]
    ids = [0]*len(flip)
    keep = []
    for i, f in enumerate(flip):
        if i < f or i == f and sign == 1:
            keep.append(i)
            ids[i] = len(keep)
            ids[f] = sign*len(keep)
    rows = [[ids[j] for matrix in matrices for j in matrix[i]] for i in keep]
    data = str.join(' ', map(str, [ell, len(rows), tries]))+'\n'
    data += '\n'.join(' '.join(map(str, row)) for row in rows)
    result = run([helper], text=True, input=data, stdout=-1, check=True)
    reduced = list(map(int, result.stdout.split()))
    assert len(reduced) == len(keep)
    f = [0 if t == 0 else reduced[abs(t)-1]*(1 if t > 0 else -1) % ell for t in ids]
    assert any(f)
    for matrix in matrices:
        for i, row in enumerate(matrix):
            assert (sum(f[j] for j in row) + 2*f[i]) % ell == 0
    assert all((f[j]-sign*f[i]) % ell == 0 for i, j in enumerate(flip))
    return f


def coprime(x, p):
    m = len(x)//2
    y = [1]+[0]*(m-1)+[1]
    while x and not x[-1]:
        x.pop()
    while y:
        inv = pow(y[-1], -1, p)
        while len(x) >= len(y):
            c = x[-1]*inv % p
            start = len(x)-len(y)
            for i, v in enumerate(y):
                x[start+i] = (x[start+i]-v*c) % p
            while x and not x[-1]:
                x.pop()
        x, y = y, x
    return len(x) == 1


def test_layers(graph, f, p, depth_limit=35):
    k = ((p*p-1) & -(p*p-1)).bit_length()-1
    assert 3 <= k <= 6
    m = 1 << k
    n0 = (k+1)//2
    failures = []
    for a in range(3, k+n0):
        if not coprime([f[i] for i in graph.labels(a)], p):
            failures.append(a)

    @lru_cache(maxsize=None)
    def good(state):
        u, v = state[2]
        a, b = (0, 1) if u else (1, 0)
        vals = {line(a+u*j, b+v*j, m): f[graph.descendant(state, a+u*j, b+v*j, k)]
                for j in range(m)}
        for t in range(0, m, 2):
            x, y = u+t*a, v+t*b
            if not coprime([vals[line(a+x*j, b+y*j, m)] for j in range(m)], p):
                return False
        return True

    reachable = {graph.step((0, 0, None), (1, 0))[0]}
    for n in range(1, depth_limit+1):
        found = n >= n0 and any(good(s) for s in sorted(reachable))
        if n >= n0 and not found:
            assert k+n <= 12
            if not coprime([f[i] for i in graph.labels(k+n)], p):
                failures.append(k+n)
        following = {graph.step(s, l)[0] for s in reachable for l in LINES if l != s[2]}
        if found and reachable <= following:
            return n, len(reachable), failures
        reachable = following
    raise RuntimeError("no stable set of directed edges")


def failed_powers17(g, f, a):
    m = 1 << (a-1)
    assert 4 <= m <= 16 and 16 % m == 0
    w = pow(3, 16//m, 17)
    assert pow(w, m//2, 17) == 16
    vals = [f[i] for i in g.labels(a)]
    return {j for j in range(1, m, 2)
            if not sum(c*pow(w, j*t, 17) for t, c in enumerate(vals)) % 17}


CASES = [(3, 19, 1), (5, 23, -1), (7, 23, 1), (11, 103, 1), (13, 7, 1),
         (17, 347, -1), (19, 59, 1), (23, 47, -1), (29, 311, 1),
         (31, 71, -1), (37, 367, -1), (41, 71, 1), (43, 479, -1),
         (47, 239, 1)]

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    helper = sys.argv[1]
    selected = set(map(int, sys.argv[2:]))
    assert selected <= {p for p, _, _ in CASES}
    missing = {}
    for p, r, sign in CASES:
        if selected and p not in selected:
            continue
        g = Graph(r)
        f = eigenvector(g, p, sign, helper)
        n, size, failures = test_layers(g, f, p)
        print(p, r, sign, n, size, failures, flush=True)
        if p in (11, 19):
            r2, sign2, expected = {11: (199, -1, [3, 8, 8, 3]),
                                   19: (359, 1, [7, 15, 4, 12])}[p]
            h = Graph(r2)
            hvec = eigenvector(h, p, sign2, helper)
            row = [hvec[j] for j in h.labels(3)]
            print(p, "level 3", r2, sign2, row, flush=True)
            # Compare up to the unspecified nonzero scalar of the eigenfunction.
            assert row[0] and all((row[0]*y-expected[0]*x) % p == 0
                                  for x, y in zip(row, expected))
            assert coprime(row, p)
            failures.remove(3)
        if p == 17:
            h = Graph(383)
            hvec = eigenvector(h, 17, 1, helper)
            for a in list(failures):
                x = failed_powers17(g, f, a)
                y = failed_powers17(h, hvec, a)
                print("17, level", a, sorted(x), sorted(y), flush=True)
                if not x & y:
                    failures.remove(a)
        missing[p] = failures
    print("remaining", {p: a for p, a in missing.items() if a})
    assert not any(missing.values())
