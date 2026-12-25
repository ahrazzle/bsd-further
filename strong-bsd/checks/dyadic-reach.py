"""Marked-graph reachability at 389. See dyadic-reach.md and dyadic-graph.py."""
from math import isqrt
from pathlib import Path
from runpy import run_path
from subprocess import run
import sys

base = run_path(str(Path(__file__).with_name("dyadic-graph.py")))
Graph, N, line, LINES = base["Graph"], base["N"], base["line"], base["LINES"]


class Bucket:
    """Feed only candidates compatible with a designated target to Graph.maps."""
    def __init__(self, index, target):
        self.index = index
        self.target = target

    def quaternions(self, norm):
        c, x, y = self.target
        for j in range(c+1):
            m = (1 << j)-1
            yield from self.index.get((j, x & m, y & m), ())


class IndexedGraph(Graph):
    def __init__(self, r):
        self.index = {}
        super().__init__(r)

    def quaternions(self, norm):
        if norm in self.norms:
            return self.norms[norm]
        r, h, k = self.r, self.alpha, self.beta
        top = 4*norm
        by_norm = {}
        for C in range(isqrt(top//r)+1):
            d = isqrt(top//r-C*C)
            for D in range(-d if C else 0, d+1):
                by_norm.setdefault(C*C+D*D, []).append((C, D))
        result = []
        for A in range(isqrt(top)+1):
            left = top-A*A
            t = pow(left, (r+1)//4, r)
            if (t*t-left) % r:
                continue
            for b0 in sorted({t, -t % r}):
                for B in range(b0, isqrt(left)+1, r):
                    for C, D in by_norm.get((left-B*B)//r, ()):
                        if (A-C) % 2 or (B-D) % 2:
                            continue
                        assert A*A+B*B+r*(C*C+D*D) == top
                        for a in ((A, -A) if A and (C or D) else (A,)):
                            for b in ((B, -B) if B and (C or D or a) else (B,)):
                                q = (a+C*h-D*k, -b+C*k+D*h, b+C*k+D*h, a-C*h+D*k)
                                assert all(x % 2 == 0 for x in q)
                                m = (a+115*b, C+115*D, -r*(C-115*D), a-115*b)
                                assert (m[0]*m[3]-m[1]*m[2]-top) % N == 0
                                result.append((tuple(x//2 for x in q), m))
        self.norms[norm] = result
        return result

    def maps(self, source, target, degree, tangent=False):
        c = target[0]
        norm = degree << (source[0]+c)
        if (norm,c) not in self.index:
            index = {}
            for q, m in self.quaternions(norm):
                a, b, x, y = q
                v = a | b | x | y
                assert v
                t = min(c, (v & -v).bit_length()-1)
                j = c-t
                if j:
                    u, w = (a, x) if (a | x) >> t & 1 else (b, y)
                    key = j, *line(u >> t, w >> t, 1 << j)
                else:
                    key = (0, 0, 0)
                index.setdefault(key, []).append((q, m))
            self.index[norm,c] = index
        options = Bucket(self.index[norm,c], target)
        return Graph.maps(options, source, target, degree, tangent)


def seed(g, s):
    x, y = 1, s
    u, v = -s, 1
    state = (0, 0, None)
    for _ in range(4):
        state, (a,b,c,d) = g.step(state, (x % 2, y % 2))
        assert (a*x+b*y) % 2 == (c*x+d*y) % 2 == 0
        x, y = (a*x+b*y)//2, (c*x+d*y)//2
        u, v = (a*u+b*v) % 16, (c*u+d*v) % 16
        assert (u | v) & 1
    i, z, back = state
    assert (u % 2, v % 2) == back
    return i, z, u, v


def rows(g):
    yield (len(g.reps),)
    for i, source in enumerate(g.reps):
        for direction in LINES:
            j, m, q, _ = g.arrows[i][direction]
            yield (j, *(x % N for x in m), *(x % 16 for x in q))
        units = list(g.maps(source, source, 1, True))
        assert len(units) == len(g.units[i])
        yield (len(units),)
        for m, q in units:
            yield (i, *(x % N for x in m), *(x % 16 for x in q))
    yield seed(g, 0)
    yield seed(g, 2)


def check(p, r, helper):
    assert p % 32 in (15, 17) and p != r
    assert all(p % d for d in range(2, isqrt(p)+1))
    trace = -sum((pow(4*x**3+4*x**2-8*x+1, (r-1)//2, r)+1) % r - 1
                 for x in range(r))
    assert (r+1-trace) % p == 0 or (r+1+trace) % p == 0
    g = IndexedGraph(r)
    depth = max(v[0] for v in g.reps)
    print("prime, r, reps, depth", p, r, len(g.reps), depth, flush=True)
    data = '\n'.join(' '.join(map(str, row)) for row in rows(g))
    outcome = run([helper], text=True, input=data, stdout=-1, check=True)
    d = list(map(int, outcome.stdout.split()))
    assert len(d) == 2 and all(4 <= t <= 53 for t in d)
    print("prime and full depths", p, *d, flush=True)


CASES = [(241, 1667), (239, 3911), (271, 4903)]

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    selected = set(map(int, sys.argv[2:]))
    assert selected <= {p for p, _ in CASES}
    for p, r in CASES:
        if not selected or p in selected:
            check(p, r, sys.argv[1])
