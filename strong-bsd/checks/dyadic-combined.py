"""Integer unit cuts and cusp ranks for dyadic-combined.md."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from pathlib import Path
from runpy import run_path

units = run_path(str(Path(__file__).with_name("dyadic-units.py")))
mul, norm, dot, det, cut, reduce_point = (
    units[name] for name in ("mul", "norm", "dot", "det", "cut", "reduce_point"))
frames = run_path(str(Path(__file__).with_name("dyadic-frames.py")))
shape, older = frames["shape"], frames["older"]


def bound(D,goal):
    def floor(j):
        depth = Q(8-j,8) + (Q(3,D) if D else 0)
        return (Q(1,2)+Q(693,1000)*(Q(27,16)*depth-max(2*depth-1,Q(0))/8)
                + (Q(1098,3200*D) if D else 0))

    k = 2*floor(4)
    assert (2*k)**4 > 32*goal**4
    vertices = set()
    for a in (k,2*k):
        for sign in (-1,1):
            for x,y,z in ((1,2,1),(3,2,1),(1,-2,-1),(1,-2,-3)):
                p,q = a.numerator,a.denominator
                vertices.add(reduce_point((2*p,sign*x*p,y*p,sign*z*p,2*q)))
    initial = [(1,0,0,0,-k),(-1,0,0,0,2*k)]
    rows = []
    t,r = (2,0,-1,0),(4,-3,2,-1)
    for b,c,d in product((-1,0,1),repeat=3):
        u = (1,b,c,d)
        if abs(norm(u))!=1:
            continue
        s = mul(u,u)
        initial.append((s[0]-1,*s[1:],0))
        rows.append((*mul(s,t),-2*floor(2)))
        rows.append((*mul(s,mul(t,r)),-4*floor(3)))
        rows.append((*mul(s,r),-4*floor(5)))

    assert all(dot(v,r)>=0 for v in vertices for r in initial)
    active = {v:sum(1<<i for i,r in enumerate(initial) if not dot(r,v))
              for v in vertices}
    rows = [tuple(int(x*r[-1].denominator) for x in r) for r in rows]
    for i,w in enumerate(rows,len(initial)):
        vertices = cut(vertices,active,w,i)
    assert len(vertices)==144
    ratios = []
    for v in vertices:
        assert all(dot(v,r)>=0 for r in initial+rows)
        a,b,c,d,h = v
        G = [[a,b,c,d],[b,2*a+c,b+d,c],[c,b+d,2*a,b-d],[d,c,b-d,2*a-c]]
        assert all(det([row[:i] for row in G[:i]])>0 for i in range(1,5))
        ratios.append(Q(det(G),8*h**4))
    assert min(ratios)>goal**4
    print("D, vertices, minimum, goal",D,len(vertices),min(ratios),goal)
    return vertices


def upper(a):
    return ((Q(1965,1000)*a+53)/Q(1477,1000))**2


def high_split(vertices):
    # If A >= 2k the homogeneous bound alone exceeds the layer-33 upper bound.
    k = 2*(Q(1,2)+Q(693,1000)*Q(27,32))
    assert Q(1965,1000)*33+53 < 118
    assert (2*k)**4*5233**2>32*118**4
    caps = [19,17,13,14]
    for a,b,c,d,h in vertices:
        G = [[a,b,c,d],[b,2*a+c,b+d,c],[c,b+d,2*a,b-d],[d,c,b-d,2*a-c]]
        for i,cap in enumerate(caps):
            minor = det([row[:i]+row[i+1:] for row in G[:i]+G[i+1:]])
            assert 118*h*minor < (cap+1)**2*det(G)
    targets = {p for p in range(5041,int(upper(33))+1,32)
               if all(p%d for d in range(2,isqrt(p)+1))}
    assert targets=={5233,5297,5393,5521,6257,6353}
    counts = {p:0 for p in targets}
    for v in product(range(caps[0]+1),*(range(-n,n+1) for n in caps[1:])):
        p = abs(norm(v))
        if p in targets:
            counts[p]+=1
            w = (*mul(v,v),-119)
            assert all(dot(w,q)>0 for q in vertices)
    assert all(counts.values())
    print("signed choices with first coefficient nonnegative",sorted(counts.items()))


def candidates():
    assert upper(58)<12780
    assert 2**58>156*(47**2+5)*16**3*12780**2
    assert Q(48,47)**2*Q(59,58)**4<2
    assert older["rules_out"](38,upper(38),16,142)
    assert Q(39,38)**4<2
    jobs = {}
    for a in range(33,38):
        for p in range(241,int(upper(a))+1,32):
            if any(p%d==0 for d in range(2,isqrt(p)+1)):
                continue
            if p in jobs or older["rules_out"](a,p,16,142):
                continue
            if a==33 and p>5009:
                continue
            if p==5009:
                b,d,h,_,t = shape(2,16,153)
                assert t==4608 and 32*156<p
                assert 2**(a-4)*t>3120*((p-1)*d*(p+t)+t*(t-1))
                jobs[p] = p,b,d,h,156,t
                continue
            q = 4 if p in {2801,2833,3697,3761,3793} else 2
            cap = (p-1)//(16*q)-16
            for d in range(4,17):
                b,d,h,n,t = shape(q,d,cap)
                assert b*n<p
                if 2**(a-4)*t>1560*q*((p-1)*d*(p+t)+t*(t-1)):
                    jobs[p] = p,b,d,h,n,t
                    break
            else:
                raise AssertionError(p)
    return list(jobs.values())


if __name__ == "__main__":
    import sys
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    high_split(bound(0,Q(1477,1000)))
    bound(64,Q(1560,1000))
    jobs = candidates()
    assert len(jobs)==42 and max(b*n for p,b,d,h,n,t in jobs)==4992
    frames["verify"](sys.argv[1],jobs)
