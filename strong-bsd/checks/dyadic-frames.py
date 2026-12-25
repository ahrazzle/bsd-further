"""Cusp rank test for dyadic-frames.md."""
from collections import Counter
from functools import lru_cache
from math import isqrt
from pathlib import Path
from runpy import run_path
from subprocess import run
import sys

older = run_path(str(Path(__file__).with_name("dyadic-osculation.py")))
coefficients, upper = older["coefficients"], older["upper"]


@lru_cache(None)
def shape(q,d,h):
    b = 16*q
    counts = [[0]*b for _ in range(d+1)]
    counts[0][0] = 1
    for i in range(b):
        if i % 16 in (1,15):
            for j in range(1,d+1):
                for r,m in enumerate(counts[j-1]):
                    counts[j][(r+i)%b] += m
    assert all(sum(v) <= h for v in zip(*counts[1:-1]))
    sizes = [min(h,sum(v)) for v in zip(*counts[1:])]
    return b,d,h,max(sizes)+16,sum(sizes)


def candidates():
    options = ([(2,d,240) for d in range(8,16)]
               + [(4,6,130), (4,7,148), (4,7,170), (4,7,220), (4,8,240)])
    jobs = {}
    for a in (37,38,39):
        bound = upper(a)
        for p in range(241,int(bound)+1,32):
            if any(p%i==0 for i in range(2,isqrt(p)+1)):
                continue
            if p in jobs or older["rules_out"](a,p,16,142):
                continue
            choices = []
            for q,d,h in options:
                b,d,h,n,t = shape(q,d,h)
                assert b*n <= 16384
                if b*n<p and 2**(a-4)*t>1560*q*((p-1)*d*(p+t)+t*(t-1)):
                    choices.append((t*n*n,(p,b,d,h,n,t)))
            jobs[p] = min(choices)[1]
    return list(jobs.values())


def verify(helper,jobs):
    cutoff = max(b*n for p,b,d,h,n,t in jobs)
    a = coefficients(cutoff-1)
    data = f"{len(a)} {len(jobs)}\n" + " ".join(map(str,a)) + "\n"
    data += "\n".join(" ".join(map(str,j)) for j in jobs)
    r = run([helper],input=data,stdout=-1,text=True,check=True)
    assert int(r.stdout)==len(jobs)
    print("primes, cutoff, counts", len(jobs), cutoff,
          sorted(Counter((b,d,h) for p,b,d,h,n,t in jobs).items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    verify(sys.argv[1],candidates())
