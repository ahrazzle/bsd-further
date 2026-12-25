"""The two smallest remaining primes with v_2(p^2-1)=5. See dyadic-thirty-two.md."""
from pathlib import Path
from runpy import run_path
import sys

fricke = run_path(str(Path(__file__).with_name("dyadic-fricke.py")))
Graph, vector = fricke["Graph"], fricke["vector"]
line, LINES, coprime = fricke["line"], fricke["LINES"], fricke["coprime"]


def cycle(g, f, p):
    assert (p*p-1) % 64 == 32
    m = 32
    for a in (6, 7):
        assert coprime([f[i] for i in g.labels(a)], p)

    def good(state):
        u, v = state[2]
        a, b = (0, 1) if u else (1, 0)
        vals = {line(a+u*j, b+v*j, m): f[g.descendant(state, a+u*j, b+v*j, 5)]
                for j in range(m)}
        assert len(vals) == m
        for t in range(0, m, 2):
            x, y = u+t*a, v+t*b
            if not coprime([vals[line(a+x*j, b+y*j, m)] for j in range(m)], p):
                return False
        return True

    def successors(state):
        return [g.step(state, l)[0] for l in LINES if l != state[2]]

    first = g.step((0, 0, None), (1, 0))[0]
    start = [t for s in successors(first) for t in successors(s)]
    path, active, closed = [], {}, set()
    stack = [iter(start)]
    while stack:
        s = next(stack[-1], None)
        if s is None:
            stack.pop()
            if path:
                t = path.pop()
                del active[t]
                closed.add(t)
        elif s in active:
            return 3+active[s], len(path)-active[s]
        elif s not in closed:
            if good(s):
                active[s] = len(path)
                path.append(s)
                stack.append(iter(successors(s)))
            else:
                closed.add(s)
    raise RuntimeError("no good cycle")


CASES = [(79, 751, 1), (113, 347, 1)]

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
