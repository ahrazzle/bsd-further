"""Exact local checks for the two-prime comparison."""
from math import gcd
from pathlib import Path
from runpy import run_path

t = run_path(str(Path(__file__).with_name("incidence-character-transfer-check.py")))
S0,S1,D,primes,selected,radical,root,leg = (t[name] for name in
    ("S0","S1","D","primes","selected","radical","root","leg"))

NORM = {
    8761: ((-70,79,1,-6),(-1,-75,1,56),(-2,7,-1,-66)),
    19441: ((-70,39,-1,-16),(-1,71,1,120),(-2,73,1,84)),
    130489: ((1,1,0,1),(D,8515,-9,-64),(-70,-347,1,-12)),
    185161: ((1,1,0,1),(D,26065,-59,48),(-70,429,1,-4)),
}


def edge(q,r):
    k=root(q,r)
    vec=0
    for i,(m,a,b,c) in enumerate(NORM[q]):
        assert a*a-q*b*b == m*c*c and gcd(a,b,c)==1
        assert leg(m,r)==1
        v=leg(a+b*k,r) or leg(a-b*k,r)
        assert v
        vec |= int(v<0)<<i
    return vec


def dot(u,v):
    return (u&v).bit_count()&1


def pairing(i,v,w):
    a,b,c=[v>>k&1 for k in range(3)]
    x,y,z=[w>>k&1 for k in range(3)]
    return (i*(b*z+c*y)+(i>>1)*(a*z+c*x)+(i>>2)*(a*y+b*x))%2


def cases(limit):
    ps=primes(limit)
    for q,data in NORM.items():
        s = S1 if data[0][0]==1 else S0
        T = 1 if s==S0 else 5
        i=radical(q,s)
        reps={}
        for r in ps:
            if not selected(r,s) or leg(q,r)!=1:
                continue
            j=radical(r,s)
            if not j or i==j:
                continue
            v=edge(q,r)
            b0,b1=dot(v,i),dot(v,j)
            if (b0^b1^pairing(i,T,j)) == 1:
                reps.setdefault((j,b0,b1),r)
        print("Prime", q, "label", i, "admissible patterns found", len(reps))



TANGENTS = {
    (8761,56809): ((-9,595748,-2881),(0,1,1),(6,13069,-1147691)),
    (8761,19441): ((-39,-1612024,-9467),(0,1,1),(-4,5089,-446811)),
    (19441,16921): ((-15,1788572,-11743),(0,1,1),(-370,-162631,-7990251)),
    (19441,33289): ((37,12908824,90843),(0,1,1),(-38,22589,758199)),
    (130489,335161): ((-4,-4633533901,-12893215),(0,1,1),(-148,-39281959,-25217390717)),
    (185161,447841): ((-29,8231887738,22035655),(0,1,1),(792,-524946289,273166356851)),
}


def evaluate(q,r,s,beta):
    alpha=(q,1,q)
    c=1 if s==S0 else -3*D
    roots=(0,10*c*q*r,17*c*q*r)
    forms,lines=[],[]
    for i,vec in enumerate(TANGENTS[q,r]):
        j,k=(i+1)%3,(i+2)%3
        form,line=[0]*4,[0]*4
        f=(roots[j]-roots[k],alpha[j],-alpha[k])
        assert sum(u*z*z for u,z in zip(f,vec))==0
        for a,b,v in zip((0,j+1,k+1),f,vec):
            form[a]=b
            line[a]=b*v
        forms.append(form)
        lines.append([x//gcd(*line) for x in line])
    total=0
    for p in (0,)+s+(q,r):
        if not p:
            z=[0]+[t["isqrt"](2**180//b) for b in alpha]
        else:
            e=44 if p==2 else 14
            if p in (q,17):
                x=(roots[1]+q*q if p==q else
                   next(j for j in range(1,17) if leg(j,17)==-1 and leg(j-roots[1],17)==1))
                z=[1]+[t["lift"](x-u,b,p,e) for u,b in zip(roots,alpha)]
            else:
                z=[0]+[t["lift"](1,b,p,e) for b in alpha]
            assert all(sum(a*y*y for a,y in zip(f,z)) % p**e==0 for f in forms)
        bits=set()
        for i in range(8):
            point=[z[0]]+[(-1)**((i>>j)&1)*z[1+j] for j in range(3)]
            vals=[sum(a*y for a,y in zip(f,point)) for f in lines]
            if p and any(not v%(p**(e-4)) for v in vals):
                continue
            if not p and any(abs(v)<=sum(map(abs,f)) for v,f in zip(vals,lines)):
                continue
            bits.add(sum(t["hilbert"](v,b,p) for v,b in zip(vals,beta))%2)
        assert len(bits)==1,(q,r,p,beta,bits)
        total^=bits.pop()
    return total


def verify_pairs():
    for q,r in TANGENTS:
        s=S0 if NORM[q][0][0]!=1 else S1
        assert selected(q,s) and selected(r,s) and leg(q,r)==1
        i,j=radical(q,s),radical(r,s)
        assert i and j and i!=j
        T=1 if s==S0 else 5
        bases=((10,-70),(1,-1),(2,-2)) if s==S0 else ((D,1),(1,D),(-30,-70))
        v=edge(q,r)
        if r in NORM:
            assert v==edge(r,q)
        for k,(a,b) in enumerate(bases):
            triple=(a,b,a*b//gcd(a,b)**2)
            actual=evaluate(q,r,s,triple)
            expected=pairing(i,T,1<<k)^dot(v,1<<k)
            assert actual==expected,(q,r,k,actual,expected)
        assert (dot(v,i)^dot(v,j)^pairing(i,T,j))==1
        print(q,r,"labels",i,j,"bits",dot(v,i),dot(v,j))


def binary_rank(columns):
    pivots={}
    for x in columns:
        while x:
            k=x.bit_length()
            if k not in pivots:
                pivots[k]=x
                break
            x ^= pivots[k]
    return len(pivots)


def rank4(label, row):
    return binary_rank([sum(pairing(label,1<<k,1<<j)<<j for j in range(3))
                        + ((row>>k)&1)*8 for k in range(3)]+[row])


def matrices():
    count=0
    for dim,T,edges in ((7,1,range(8)),(3,5,range(0,8,2))):
        for i in range(1,dim+1):
            for j in range(1,dim+1):
                if i==j:
                    continue
                for v in edges:
                    aa=dot(v,i)
                    bb=dot(v,j)
                    row=v^sum(pairing(i,T,1<<k)<<k for k in range(3))
                    assert rank4(i^j,row) == 2+2*(aa^bb^pairing(i,T,j))
                    assert rank4(i,v)==2+2*aa and rank4(j,v)==2+2*bb
                    count+=1
    print("Alternating matrix tests",count)


if __name__=="__main__":
    cases(500000)
    verify_pairs()
    matrices()
