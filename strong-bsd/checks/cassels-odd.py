"""Local two-primary tests for cassels-odd.md."""
from math import isqrt
from runpy import run_path
from pathlib import Path

m = run_path(str(Path(__file__).with_name('cassels-period-field.py')))
p = 15121
basis = m['fixed'] + [p]
G = [(170,-10),(10,-70),(1,-1),(2,-2)]


def real_signs(alpha, beta, lines):
    # Use x=20p if the two last coordinates are positive, x=p otherwise.
    x = (20 if alpha[1]>0 else 1)*p
    scale = 1 << 100
    lower = [scale]+[isqrt((x-i*p)*scale**2//a) for i,a in zip((0,10,17),alpha)]
    assert all((x-i*p)*a > 0 for i,a in zip((0,10,17),alpha))
    for signs in [(1,1,1,1),(1,-1,1,-1),(1,1,-1,-1),(1,-1,-1,-1)]:
        vals = [sum(s*b*u for s,b,u in zip(signs,row,lower)) for row in lines]
        if all(abs(t)>sum(map(abs,row)) for t,row in zip(vals,lines)):
            return tuple(m['hilbert'](v,b,0) for v,b in zip(vals,beta))
    raise ValueError('real tangent')


def run():
    assert all(p%q for q in range(2,isqrt(p)+1))
    V = m['solve'](basis,[])
    W = m['solve'](basis,[p])
    assert len(W)==64 and len(V)==16 and V <= W
    vec = {m['unpack'](z,basis):z for z in W}
    assert len(m['span']([vec[a] for a in G+[(170,-10*p),(10*p,-70)]])) == 64
    triples = [m['triple'](v) for v in G]
    matrix = []
    for alpha in triples:
        forms,lines,tans = m['tangents'](p,alpha,basis[1:])
        row = []
        locations = []
        for beta in triples:
            symbols = {q:m['local_bits'](p,alpha,beta,q,forms,lines) for q in basis[1:]}
            symbols[0] = real_signs(alpha,beta,lines)
            odd = [q for q,v in symbols.items() if sum(v)%2]
            row.append(len(odd)%2)
            locations.append(odd)
        print(alpha,'tangents',tans,'row',row,'places',locations)
        matrix.append(row)
    assert all(not row[i] for i,row in enumerate(matrix))
    assert matrix == list(map(list,zip(*matrix)))
    assert len(m['span']([sum(x<<i for i,x in enumerate(row)) for row in matrix]))==16
    print('perfect pairing on dimension four')


if __name__=='__main__':
    run()
