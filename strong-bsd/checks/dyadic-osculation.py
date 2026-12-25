"""Exact rank and size checks for dyadic-osculation.md."""
from collections import Counter
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from runpy import run_path
from subprocess import run
import sys

coefficients = run_path(str(Path(__file__).with_name("dyadic-uniform.py")))["coefficients"]


def upper(a):
    return (Q(2379, 1640)*(Q(1965, 1000)*a+53))**2


def rules_out(a, p, d, t):
    return 2**(a-4)*t > 1560*((p-1)*(d*p+d*t)+t*(t-1))


def verify(helper):
    small = [(i, j) for i in range(13) for j in range(17-i) if i+j]
    assert len(small) == 142
    for u in (1, 3):
        vals = {i*u+j*(16-u) for i, j in small}
        assert len(vals) == len(small) and max(vals) <= 240
    assert rules_out(42, upper(42), 16, len(small))
    assert Q(43, 42)**4 < 2
    assert upper(41) < 37540
    jobs = {}
    for a in (40, 41):
        for p in range(241, 37540, 32):
            if p >= upper(a) or any(p % i == 0 for i in range(2, isqrt(p)+1)):
                continue
            if rules_out(a, p, 16, len(small)):
                continue
            d = next(d for d in (24,32,40,48,56,64) if rules_out(a, p, d, d*(d+3)//2))
            jobs[p] = max(jobs.get(p, 0), d)
    assert min(jobs) > 19000
    cutoff = max((d*(d+3)//32+16)*16 for d in jobs.values())
    assert cutoff < min(jobs)
    a = coefficients(cutoff-1)
    assert [a[i] for i in [1, 3, 13, 15]] == [1, -2, -3, 6]
    data = f"{len(a)} {len(jobs)}\n" + " ".join(map(str, a)) + "\n"
    data += "\n".join(f"{p} {d}" for p,d in jobs.items())
    r = run([helper], input=data, stdout=-1, text=True, check=True)
    assert int(r.stdout) == len(jobs)
    print("primes, cutoff, degrees",len(jobs),cutoff,sorted(Counter(jobs.values()).items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    verify(sys.argv[1])
