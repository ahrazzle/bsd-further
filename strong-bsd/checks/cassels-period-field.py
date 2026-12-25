"""Search and verify the conic pairings in cassels-period-field.md."""
from fractions import Fraction as F
from itertools import product
from math import gcd, prod, isqrt
from pathlib import Path
from runpy import run_path

here = Path(__file__).parent
two = run_path(str(here/'cassels-full-two.py'))
pairing = run_path(str(here/'cassels-full-pair.py'))
loc, solve, unpack, span = [two[k] for k in ('loc', 'solve', 'unpack', 'span')]
unit, root, hilbert = [pairing[k] for k in ('unit', 'root', 'hilbert')]
fixed = [-1, 2, 5, 7, 17]


def add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u and y == -v:
        return None
    slope = F(v-y, u-x) if x != u else F(3*x*x-54*x+170, 2*y)
    z = slope*slope+27-x-u
    return z, slope*(x-z)-y


points = [None]
for gen in [(0,0), (10,0), (1,12), (8,12)]:
    points += [add(P, gen) for P in points]
for P in points[1:]:
    x,y = P
    assert y*y == x*(x-10)*(x-17)


def reduced_basis(basis, weights):
    # Exact dimension-three Gram-Schmidt, with positive diagonal weights.
    def dot(x, y):
        return sum(a*b*w for a,b,w in zip(x,y,weights))
    def sub(x,y,k):
        return [a-k*b for a,b in zip(x,y)]
    def gram():
        out, mu = [], []
        for x in basis:
            row = []
            for y in out:
                v = F(dot(x,y),dot(y,y))
                row.append(v)
                x = sub(x,y,v)
            mu.append(row)
            out.append(x)
        return mu, [dot(x,x) for x in out]
    i = 1
    while i < 3:
        for j in range(i-1,-1,-1):
            mu,norm = gram()
            basis[i] = sub(basis[i],basis[j],round(mu[i][j]))
        mu,norm = gram()
        if norm[i] >= (F(3,4)-mu[i][i-1]**2)*norm[i-1]:
            i += 1
        else:
            basis[i-1],basis[i] = basis[i],basis[i-1]
            i = max(1,i-1)
    return basis


def ternary(form, primes):
    # Starting coefficients are squarefree. For a prime occurring twice,
    # multiply the remaining variable by p, then divide through by p.
    a = list(form)
    scales = [1]*3
    for p in primes:
        indices = [i for i in range(3) if a[i]%p == 0]
        if len(indices) == 2:
            j = 3-sum(indices)
            scales[j] *= p
            a[j] *= p*p
        if len(indices) >= 2:
            a = [x//p for x in a]
    basis = [[int(i==j) for j in range(3)] for i in range(3)]
    for p in primes:
        indices = [i for i in range(3) if a[i]%p == 0]
        if not indices:
            continue
        i, = indices
        j,k = (i+1)%3,(i+2)%3
        r = next(r for r in range(p) if (a[k]*r*r+a[j])%p==0)
        def linear(v):
            return (v[k]-r*v[j])%p
        t = next(t for t in range(3) if linear(basis[t]))
        pivot = basis[t]
        inv = pow(linear(pivot), -1, p)
        for l in range(3):
            if l == t:
                continue
            b = (linear(basis[l])*inv)%p
            basis[l] = [x-b*y for x,y in zip(basis[l],pivot)]
        basis[t] = [p*x for x in pivot]
        basis = reduced_basis(basis, list(map(abs,a)))
    for coeff in product([0,1,-1,2,-2,3,-3,4,-4],repeat=3):
        if not any(coeff):
            continue
        z = [sum(a*b for a,b in zip(row,coeff)) for row in zip(*basis)]
        if sum(c*t*t for c,t in zip(a,z)):
            continue
        w = [t*u for t,u in zip(z,scales)]
        v = [t//gcd(*w) for t in w]
        assert sum(c*t*t for c,t in zip(form,v)) == 0
        return v
    raise ValueError(('no tangent',form))


def tangents(d, b, primes):
    roots = [0,10*d,17*d]
    lines, forms, tangents = [], [], []
    for i in range(3):
        j,k = (i+1)%3, (i+2)%3
        f = [roots[j]-roots[k],b[j],-b[k]]
        v = ternary(f, primes)
        tangents.append(v)
        line, form = [0]*4, [0]*4
        for l,r,t in zip((0,j+1,k+1),f,v):
            line[l] = r*t
            form[l] = r
        lines.append([x//gcd(*line) for x in line])
        forms.append(form)
    return forms, lines, tangents


def root_data(t, p):
    if not t:
        return (0,0,1)
    a,u = unit(t.numerator,p)
    b,v = unit(t.denominator,p)
    if (a-b)%2 or loc(u*v,p):
        return None
    return ((a-b)//2,u,v)


def local_solutions(d, b, p, e):
    # At bad primes from the original curve use a point of the rational
    # basis after twisting locally by a square. At new primes use torsion.
    for P in (points[:4] if d%p==0 else points):
        vals = [F(1,a) if P is None else F(d*(P[0]-r),a)
                for r,a in zip((0,10,17),b)]
        data = [root_data(t,p) for t in vals]
        if None in data:
            continue
        k = max([0]+[-s for s,u,v in data])
        y = [p**(s+k)*root(u,v,p,e) for s,u,v in data]
        for signs in product((1,-1),repeat=3):
            yield [int(P is not None)*p**k]+[a*u for a,u in zip(signs,y)]


def local_bits(d, alpha, beta, p, forms, lines):
    e = 36 if p==2 else 14
    signs = set()
    output = None
    for z in local_solutions(d,alpha,p,e):
        for f in forms:
            assert sum(x*y*y for x,y in zip(f,z)) % (p**e) == 0
        vals = [sum(x*y for x,y in zip(f,z)) for f in lines]
        if all(x%(p**(e-4)) for x in vals):
            bits = tuple(hilbert(x,b,p) for x,b in zip(vals,beta))
            signs.add(sum(bits)%2)
            output = bits
    assert len(signs)==1, (d,p,signs)
    return output


def triple(p):
    x,y=p
    return x,y,x*y//gcd(x,y)**2


def test(ps, verbose=False):
    basis = fixed+ps
    d = prod(ps)
    W = solve(basis,ps)
    V = solve(basis,[])
    if len(W)!=16 or len(V&W)!=1:
        return
    v = {unpack(x,basis):x for x in W}
    generators = [v[170,-10*d],v[10*d,-70]]
    extra = []
    for a in sorted(v):
        if a[1]>0 and v[a] not in span(generators):
            generators.append(v[a])
            extra.append(triple(a))
    assert len(extra)==2 and len(span(generators))==16
    results = []
    for alpha,beta in [extra,extra[::-1]]:
        primes = basis[1:]
        forms,lines,tans = tangents(d,alpha,primes)
        locals_ = {p:local_bits(d,alpha,beta,p,forms,lines) for p in primes}
        odd = [p for p,values in locals_.items() if sum(values)%2]
        if verbose:
            print('alpha beta',alpha,beta)
            print('tangents',tans, 'odd places',odd)
        results.append(len(odd)%2)
    assert results[0]==results[1]
    return results[0]


def candidates(limit):
    primes = [q for q in range(3,limit//(3*11*13*19*23)+2,2) if q not in fixed
              and all(q%i for i in range(3,isqrt(q)+1,2))]
    def visit(A, start, n):
        if len(A)==6:
            if all(not loc(n,p) for p in fixed[1:]):
                yield n,A
            return
        for i in range(start,len(primes)):
            q=primes[i]
            if n*q**(6-len(A))>limit:
                break
            yield from visit(A+[q],i+1,n*q)
    return sorted(visit([],0,1))


if __name__=='__main__':
    for d,ps in candidates(100000000):
        answer = test(ps)
        if answer is not None:
            print(d,ps,'bit',answer)
            if answer:
                test(ps,True)
                break
