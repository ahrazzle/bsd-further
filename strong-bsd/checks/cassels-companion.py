"""Point and two-Selmer check for the reflected twist."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from runpy import run_path

m = run_path(str(Path(__file__).with_name('cassels-full-two.py')))
loc, dot, kernel, full, unpack = [m[k] for k in ('loc','dot','kernel','full','unpack')]
d = -3*15121
points = [
    (F(-694525123277807699491417470,962684290738440803569),
     F(2927737064810653034288548175620735656600,29869353825875909826463462536503)),
    (F(14139648000,49), F(1684917065275200,343)),
]
classes = [(170,-10*d),(10*d,-70),(-30,-70),(170,30)]
basis = [-1,2,3,5,7,17,15121]
extra = {2:8,5:3,7:1,17:6}


def rhs(x):
    return x*(x-10*d)*(x-17*d)


def square(z):
    return z > 0 and isqrt(z.numerator)**2 == z.numerator and isqrt(z.denominator)**2 == z.denominator


def run():
    for (x,y),(a,b) in zip(points,classes[2:]):
        assert rhs(x)==y*y and square(x/a) and square((x-10*d)/b)
        slope = (3*x*x-54*d*x+170*d**2)/(2*y)
        u = slope**2+27*d-2*x
        assert u.numerator%3 and u.denominator%3
        print('x(2P) mod 3',u.numerator*pow(u.denominator,-1,3)%3)

    rows = []
    for p in [0]+basis[1:]:
        gens = classes.copy()
        if p in extra:
            x = extra[p]
            assert not loc(rhs(x),p)
            gens.append((x,x-10*d))
        good = full(gens,p)
        for v in range(1,64):
            if not any(dot(v,z) for z in good):
                rows.append(sum(dot(v,loc(q,p)<<(3*j)) << (i+j*len(basis))
                                for j in range(2) for i,q in enumerate(basis)))
    selmer = kernel(rows,2*len(basis))
    print('two-Selmer order',len(selmer))
    pairs = [(z,*unpack(z,basis)) for z in selmer]
    vectors = [next(z for z,u,v in pairs if square(F(a,u)) and square(F(b,v)))
               for a,b in classes]
    assert len(selmer)==len(m['span'](vectors))==16


if __name__=='__main__':
    run()
