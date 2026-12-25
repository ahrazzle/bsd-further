"""Rational vertex checks for dyadic-units.md."""
from itertools import product
from math import gcd
from fractions import Fraction as Q


def mul(u,v):
    a,b,c,d = u
    A,B,C,D = v
    return (a*A+2*(b*B+c*C+d*D),
            a*B+b*A+b*C+c*B+c*D+d*C,
            a*C+c*A+b*B-d*D+b*D+d*B,
            a*D+d*A+b*C+c*B-c*D-d*C)


def norm(u):
    a,b,c,d = u
    return (a*a+2*(c*c-b*b-d*d))**2-2*(2*a*c-b*b+d*d-2*b*d)**2


def dot(u,v):
    return sum(a*b for a,b in zip(u,v,strict=True))


def reduce_point(v):
    g = gcd(*v)
    assert v[-1]>0 and g>0
    return tuple(a//g for a in v)


def cut(vertices,active,r,i):
    keep, pos, neg = set(), [], []
    for v in vertices:
        b = dot(v,r)
        if b>=0:
            keep.add(v)
        if b>0:
            pos.append((v,b))
        elif b<0:
            neg.append((v,b))
        else:
            active[v] |= 1<<i
    for v,b in pos:
        for w,c in neg:
            common = active[v] & active[w]
            if common.bit_count() < 3:
                continue
            if any(y!=v and y!=w and active[y]&common==common for y in vertices):
                continue
            z = reduce_point(tuple(b*y-c*x for x,y in zip(v,w,strict=True)))
            keep.add(z)
            active[z] = common | (1<<i)
            assert dot(r,z)==0
    return keep


def det(M):
    if len(M)==1:
        return M[0][0]
    return sum((-1)**i*x*det([v[:i]+v[i+1:] for v in M[1:]])
               for i,x in enumerate(M[0]))


def check(D,goal):
    extra = Q(4158,1000*D) if D else 0

    def floor(j):
        return Q(164,100)-Q(693*j,4000)+extra

    k = 2*floor(4)
    # 1 <= a/k <= 2, |b| <= 3a/2, |c| <= a, |d| <= 3a/2.
    initial = [(1,0,0,0,-k),(-1,0,0,0,2*k)]
    for s in (-1,1):
        initial.extend([(3,2*s,0,0,0),(1,0,s,0,0),(3,0,0,2*s,0)])

    vertices = set()
    for a in (k,2*k):
        for x,y,z in product((-1,1),repeat=3):
            v = (2*a.numerator,3*a.numerator*x,2*a.numerator*y,
                 3*a.numerator*z,2*a.denominator)
            vertices.add(reduce_point(v))
    active = {v:sum(1<<i for i,r in enumerate(initial) if not dot(r,v))
              for v in vertices}
    assert len(vertices)==16 and all(t.bit_count()==4 for t in active.values())

    # Twice 1/T^2 and twice 1/U^2.
    t,r = (2,0,-1,0),(4,-3,2,-1)
    assert mul(t,(2,0,1,0))==mul(r,(2,1,0,0))==(2,0,0,0)
    units = [u for u in product((-1,0,1),repeat=4)
             if u[0]==1 and abs(norm(u))==1]
    rows = []
    for u in units:
        s = mul(u,u)
        rows.append((s[0]-1,*s[1:],0))
        rows.append((*mul(s,t),-2*floor(2)))
        rows.append((*mul(s,mul(t,r)),-4*floor(3)))
        rows.append((*mul(s,r),-4*floor(5)))

    simple = [(1,0,x,0) for x in (1,-1)]+[(1,x,0,0) for x in (1,-1)]
    simple += [(1,0,0,x) for x in (1,-1)]
    assert all(u in units for u in simple)

    # All cuts use integer rows, so all projective points stay integral.
    rows = [tuple(int(x*r[-1].denominator) for x in r) for r in rows]
    rows.sort(key=lambda w:bool(w[-1]))
    for i,w in enumerate(rows,len(initial)):
        vertices = cut(vertices,active,w,i)
        if i+1==len(initial)+len(units):
            expected = {(x*s,y,z*s) for s in (-1,1)
                        for x,y,z in ((1,2,1),(3,2,1),(1,-2,-1),(1,-2,-3))}
            got = set()
            for a,b,c,d,h in vertices:
                got.add((Q(2*b,a),Q(2*c,a),Q(2*d,a)))
                G = [[a,b,c,d],[b,2*a+c,b+d,c],[c,b+d,2*a,b-d],[d,c,b-d,2*a-c]]
                assert all(det([row[:j] for row in G[:j]])>0 for j in range(1,5))
                assert 4*det(G)==a**4
            assert got==expected
    assert len(vertices)==135 and (2*k)**4 > 32*goal**4
    ratios = []
    for v in vertices:
        assert all(dot(v,r)>=0 for r in initial+rows)
        a,b,c,d,h = v
        G = [[a,b,c,d],[b,2*a+c,b+d,c],[c,b+d,2*a,b-d],[d,c,b-d,2*a-c]]
        assert all(det([row[:i] for row in G[:i]])>0 for i in range(1,5))
        ratios.append(Q(det(G),8*h**4))
    assert min(ratios)>goal**4
    print(D,len(vertices),min(ratios),goal)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    check(0,Q(1287,1000))
    check(64,Q(1371,1000))
