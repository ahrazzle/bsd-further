"""Exact checks for dyadic-siblings.md. Keep dyadic-uniform.py alongside."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from runpy import run_path

coefficients = run_path(str(Path(__file__).with_name('dyadic-uniform.py')))['coefficients']
N, B = 389, 1170
PI, PI0, AREA = Q(31416, 10000), Q(31415, 10000), Q(973, 100)
K, SCALE = 2048, 1 << 80


def exp_sum(x, m=48):
    z = Q(1)
    for i in range(m, 0, -1):
        z = 1 + x*z/i
    return z


def powers(y, upper):
    x = -2*(PI0 if upper else PI)*y/N
    assert -1 < x < 0
    q = exp_sum(x, 10 if upper else 11)
    u = int(q*SCALE) + int(upper)
    assert u <= Q(9862, 10000)*SCALE
    v = [SCALE]
    adjust = SCALE-1 if upper else 0
    for _ in range(2*K):
        v.append((u*v[-1]+adjust)//SCALE)
    return v


def mass():
    r = Q(9862, 10000)
    full = 2*r/(1-r)**2
    tail = 2*r**(K+1)*(K+1+r/(1-r))/(1-r)
    assert 2*full*tail < Q(1, 100)
    assert 2*tail < Q(1, 10**6)
    start = Q(866, 1000)
    assert start**2 < Q(3, 4) < Q(867, 1000)**2
    assert exp_sum(4*PI0*start) > 50000
    assert 2*PI*4/AREA*Q(50000, 49999**2) < Q(1, 1000)
    a = coefficients(K)
    upper, lower = [], []
    for y in (start, Q(11, 10), Q(3, 2), Q(2)):
        hi, lo = powers(y, True), powers(y, False)
        u = sum((a[n]**2*hi[2*n]+n-1)//n for n in range(1, K+1))
        l = sum(a[n]**2*lo[2*n]//n for n in range(1, K+1))
        upper.append(2*PI/AREA*(Q(u, SCALE)+Q(1, 10**6))+Q(1, 1000))
        lower.append(2*PI0/AREA*Q(l, SCALE))
    assert upper[0] < Q(448, 10)
    lower.append(Q(0))
    for i, c in enumerate((101, 100, 68, 182)):
        assert upper[i]-lower[i+1] < Q(c, 10)
    v = powers(start, True)
    cross = 2*sum(abs(a[n]*a[m])*v[n+m] for n in range(1, K+1)
                  for m in range(n+N, K+1, N))
    error = Q(cross, SCALE)+Q(1, 100)
    omitted = Q(0)
    for j in range(870, 1000, 3):
        width = Q(2*isqrt(10**6-j*j), 1000)
        v = powers(Q(j, 1000), False)
        diag = Q(sum(a[n]**2*v[2*n] for n in range(1, K+1)), SCALE)
        assert diag > error
        omitted += width*Q(3, 1000)*(diag-error)
    assert 8*PI0**2*omitted/(N*AREA) > Q(39, 10)
    print("degree <= 40 and strip mass bounds pass")


def constants():
    def L(r):
        return 300*r*(1+4*r+r*r)/(1-r)**4

    def D(r):
        return 24*r/(1-r)**2

    def bound(r, c):
        x = c-D(r)-r
        assert x > 0 and exp_sum(x) > (1+L(r))**3

    rows = [(866, 1250, 700, 104), (1100, 857, 110, 57),
            (1500, 431, 8, 27), (2000, 140, 1, 9)]
    for j, e, h, C in rows:
        r = 1/exp_sum(PI0*Q(j, 1000))
        r = Q(int(r*10**8)+1, 10**8)
        bound(r**4, Q(2, 100))
        bound(r, Q(e, 100))
        if j == 866:
            assert 2*PI*Q(11, 10) < Q(h, 100)
        else:
            x = Q(h, 100)-D(r*r)
            assert x > 0 and L(r*r) < 1 and exp_sum(x)*(1-L(r*r))**3 > 1
        assert 3*2+6*e+4*h <= 100*C
    I = 5*PI*3030/AREA + Q(104*101+57*100+27*68+9*182, 10)
    assert 5*2*PI0*Q(866, 1000)+104 > 131
    I -= 131*Q(39, 10)
    assert I < 6400
    assert exp_sum(Q(249, 1000))*Q(78, 100) > 1
    assert 2*6400+B*Q(777, 1000) < 13720
    assert exp_sum(Q(14)) > 401*(B+1)
    assert exp_sum(Q(26)) > 500000*B
    assert exp_sum(Q(9, 10)) > 1+L(Q(44, 10000))
    assert exp_sum(2*PI0*Q(866, 1000))*Q(44, 10000) > 1
    assert exp_sum(2*PI0) > 500
    assert 2*PI+D(Q(1, 500)) < Q(64, 10)
    assert 1+Q(694, 1000)+Q(48, 1024) < Q(7, 4)
    # The largest upper bound in the disk estimate occurs at n=20.
    root = Q(1415, 1000)
    assert root**2 > 2
    assert PI/3+PI/2*(8*root/3*6+2)/2**10 < Q(11,10)
    assert Q(64, 10)-6*Q(693, 1000)*(1-Q(1, 2**20))+6*Q(11, 10)+Q(27, 10) < 13
    print("logarithmic moment < 6400 and coefficient bounds pass")


def height():
    for first, last, q, w, C in [(21, 21, 3500, 895, 113),
                                 (22, 28, 8000, 1690, 113),
                                 (29, 60, 10**6, 130000, Q(1661,10)),
                                 (61, 65, 10**6, 130000, 176)]:
        for A in range(10, 401, 10):
            b = q+B-1
            u = A*q//B+w
            s = b*(u-A+1)
            t = (b-B)*(u+1)
            assert s > t and 0 <= B*u-A*q < 2**(first-1)
            assert u+1 <= 500000
            j = Q(4164, 1000)*(last-1)+13
            assert (u*j+Q(13800*s, s-t)+26)/q + 1 < C
    assert Q(1415, 1000)*Q(1661, 10) < Q(156, 100)*151
    assert Q(1415, 1000)*176 < Q(156, 100)*167
    assert Q(140*187+78*249, 218*151**2)*170 < Q(156, 100)
    assert 2**(61-7) >= (600*61*3391)**2
    print("height bounds, prime thresholds and 151 test pass")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    mass()
    constants()
    height()
