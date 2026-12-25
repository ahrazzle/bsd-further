"""Residual prime checks for dyadic-fricke.md. See also dyadic-graph.py."""
from pathlib import Path
from runpy import run_path
from subprocess import run
from math import isqrt
import sys

graph = run_path(str(Path(__file__).with_name("dyadic-graph.py")))
Graph, N, LINES = graph['Graph'], graph['N'], graph['LINES']
mult, act, line = graph['mult'], graph['act'], graph['line']
coprime = graph['coprime']


def fricke(g):
    # Transport a degree-389 map over simultaneous degree-two quotients.
    P = 43-2*max(v[0] for v in g.reps)
    data = [(0, 0, 0, N, (17, 10, -10, 17), P)]
    W = [None]*len(g.vertices)
    W[g.repr[0][0]] = g.repr[0][N]
    for i, z, j, v, R, depth in data:
        assert depth > 1
        e, f, h, k = R
        assert (e*k-f*h) % 2
        for u, w in LINES:
            ii, a, M, _ = g.arrows[i][(u, w)]
            zz = act(a, z)
            target = g.repr[ii][zz]
            u1, w1 = (e*u+f*w) % 2, (h*u+k*w) % 2
            jj, b, L, _ = g.arrows[j][(u1, w1)]
            vv = act(b, v)
            dual = g.repr[jj][vv]
            if W[target] is not None:
                assert W[target] == dual
                continue
            W[target] = dual
            x, y, t, s = M
            T = mult(L, mult(R, (s, -y, -t, x)))
            assert all(c % 2 == 0 for c in T)
            R1 = tuple(c//2 % (1 << (depth-1)) for c in T)
            data.append((ii, zz, jj, vv, R1, depth-1))
    assert len(data) == len(W) and all(W[j] == i for i, j in enumerate(W))
    return W, max(P-t[-1] for t in data)


def vector(g, p, sign, helper):
    r = g.r
    assert sign in (-1, 1) and 2 < p < 10000 and p != r
    assert all(p % d for d in range(2, isqrt(p)+1))
    trace = -sum((pow(4*x**3+4*x**2-8*x+1, (r-1)//2, r)+1) % r - 1
                 for x in range(r))
    assert (r+1-sign*trace) % p == 0
    F = g.frobenius()
    W, depth = fricke(g)
    assert all(F[W[i]] == W[F[i]] for i in range(len(F)))
    ids = [None]*len(F)
    keep = []
    for i in range(len(F)):
        if ids[i] is not None:
            continue
        orbit = [(i, 1), (F[i], sign), (W[i], -1), (W[F[i]], -sign)]
        if any(j == k and s != t for j, s in orbit for k, t in orbit):
            for j, _ in orbit:
                ids[j] = 0
        else:
            keep.append(i)
            for j, s in orbit:
                ids[j] = s*len(keep)
    print("prime, r, depth, dimension", p, r, depth, len(keep), flush=True)
    matrices = [g.edges(q) for q in (2, 3)]
    rows = [[ids[j] for mat in matrices for j in mat[i]] for i in keep]
    data = f"{p} {len(rows)} 4\n"
    data += '\n'.join(' '.join(map(str, row)) for row in rows)
    result = run([helper], text=True, input=data, stdout=-1, check=True)
    reduced = list(map(int, result.stdout.split()))
    assert len(reduced) == len(keep)
    f = [0 if t == 0 else reduced[abs(t)-1]*(1 if t > 0 else -1) % p for t in ids]
    assert any(f)
    for mat in matrices:
        for i, row in enumerate(mat):
            assert (sum(f[j] for j in row) + 2*f[i]) % p == 0
    assert all((f[j]-sign*f[i]) % p == 0 for i, j in enumerate(F))
    assert all((f[j]+f[i]) % p == 0 for i, j in enumerate(W))
    return f


def cycle(g, f, p):
    assert (p*p-1) % 32 == 16
    m = 16
    def good(state):
        u, v = state[2]
        a, b = (0, 1) if u else (1, 0)
        vals = {line(a+u*j, b+v*j, m): f[g.descendant(state, a+u*j, b+v*j, 4)]
                for j in range(m)}
        assert len(vals) == m
        for t in range(0, m, 2):
            x, y = u+t*a, v+t*b
            if not coprime([vals[line(a+x*j, b+y*j, m)] for j in range(m)], p):
                return False
        return True

    state = g.step((0, 0, None), (1, 0))[0]
    seen = {}
    while state not in seen:
        seen[state] = len(seen)+1
        state = next(s for l in LINES if l != state[2]
                     for s, _ in (g.step(state, l),) if good(s))
    return seen[state], len(seen)+1-seen[state]


CASES = [(71, 151, -1), (73, 67, 1), (137, 251, -1),
         (89, 1259, -1), (103, 1451, -1)]

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    selected = set(map(int, sys.argv[2:]))
    assert selected <= {p for p, _, _ in CASES}
    for p, r, sign in CASES:
        if selected and p not in selected:
            continue
        g = Graph(r)
        f = vector(g, p, sign, sys.argv[1])
        j, length = cycle(g, f, p)
        print("prime, initial cycle index, period", p, j, length, flush=True)
