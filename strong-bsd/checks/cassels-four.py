"""All six rational two-descent comparisons for the rank-four example."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

data=run_path(str(Path(__file__).with_name('cassels-full-two.py')))
loc,span,full,dot,kernel,unpack=[data[k] for k in ('loc','span','full','dot','kernel','unpack')]
D=15121
basis=[-1,2,3,5,7,17,D]
places=[0]+basis[1:]
curves={'E':1,'A':D,'C':-3,'B':-3*D}


def image(d,p):
    if p in (3,D) and d%p:
        return span([1,8])
    if p in (3,D):
        return full([(170,-10*d),(10*d,-70)],p)
    if d>0:
        assert loc(d,p)==0
        return full(data['G'],p)
    assert loc(D,p)==0
    generators=[(170,30),(-30,-70)]
    if p:
        x={2:8,5:3,7:1,17:6}[p]
        assert loc(x*(x+30*D)*(x+51*D),p)==0
        generators.append((x,x+30*D))
    return full(generators,p)


def select(images):
    rows=[]
    for p,values in images.items():
        for v in range(1,64):
            if not any(dot(v,u) for u in values):
                rows.append(sum(dot(v,loc(q,p)<<(3*j))<<(i+len(basis)*j)
                                for j in range(2) for i,q in enumerate(basis)))
    return kernel(rows,2*len(basis))


def dim(space):
    n=len(space)
    assert n and not n&(n-1)
    return n.bit_length()-1


def run():
    assert all(loc(D,p)==0 for p in places[:-1])
    assert all(loc(p,D)==0 for p in basis[:-1])
    local={a:{p:image(d,p) for p in places} for a,d in curves.items()}
    sel={a:select(images) for a,images in local.items()}
    point=sel.copy()
    point['A']=span(next(z for z in sel['A'] if unpack(z,basis)==v)
                    for v in [(170,-10*D),(10*D,-70)])
    assert [dim(sel[a]) for a in curves]==[4,6,2,4]
    for a,b in combinations(curves,2):
        norms=[dim(local[a][p])-dim(local[a][p]&local[b][p]) for p in places]
        U=sel[a]&sel[b]
        points=point[a]&point[b]
        print(a+b,'norms',norms,'sum',sum(norms),'Selmer intersection',dim(U),
              'point intersection',dim(points))
        assert (sum(norms),dim(U),dim(points))=={
                'EA':(2,4,0),'EC':(6,0,0),'EB':(8,0,0),
                'AC':(8,0,0),'AB':(6,2,0),'CB':(2,2,2)}[a+b]
    assert {unpack(z,basis) for z in sel['A']&sel['B']}=={(a,b) for a in (1,D) for b in (1,D)}
    assert sel['C']<=sel['B'] and sel['E']<=sel['A']


if __name__=='__main__':
    run()
