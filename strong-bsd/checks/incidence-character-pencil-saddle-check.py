#!/usr/bin/env python3
"""Rational and numerical checks for the simultaneous pencil coefficients."""
from fractions import Fraction as Fr
from math import atan2, cos, exp, fsum, isqrt, log, pi, sqrt


def traces(p, a, N):
    h = [2,a]
    for j in range(2,N+1):
        h.append(a*h[-1]-p*h[-2])
    return h


def classification():
    exceptions = []
    lower = {3:7, 5:43, 7:37, 11:100, 13:110}
    for p,bound in lower.items():
        for a in range(1,isqrt(4*p)+1):
            h = traces(p,a,62)
            residual = sum((Fr(1,p**(2*j))+Fr(h[2*j],2*p**(2*j)))/(2*j*j)
                           for j in range(1,32,2))
            other = sum(Fr(h[j],j*j*p**j) for j in range(1,32,2))
            lo = Fr(333,106)**2/16 + residual-other-Fr(2,10**8)
            hi = Fr(355,113)**2/16 + residual-other+Fr(2,10**8)
            if hi < 0:
                assert -hi > Fr(bound,1000)
                exceptions.append((p,a))
            else:
                assert lo > Fr(bound,1000)
    assert exceptions == [(3,2),(3,3),(5,4),(7,5)]
    return exceptions


def coefficients(p, a, N):
    # b_k = p^k [t^k] C_p(t), h_k = k p^k [t^k] log C_p(t).
    h = [0]*(N+1)
    P = [p**i for i in range(N+1)]
    T = traces(p,a,N)
    for j in range(1,N+1):
        u = T[j]+(0 if j%2 else 2*(1+P[j]))
        for l in range(1,N//j+1):
            h[l*j] += (-1)**l*l*P[(l-1)*j]*u
    b = [1]
    for k in range(1,N+1):
        z = sum(h[i]*b[k-i] for i in range(1,k+1))
        assert z%k == 0
        b.append(z//k)
    assert b[1] == -a and b[2] == -p*p+p-1+a*p
    assert a or all(t == 0 for t in b[1::2])
    return [u/v for u,v in zip(b,P)], [0]+[h[k]/(k*P[k]) for k in range(1,N+1)], b


def constants(p,a):
    hs = traces(p,a,80)
    ts = [x/p**i for i,x in enumerate(hs)]
    A = pi*pi/16+sum((p**(-2*j)+ts[2*j]/2)/(2*j*j) for j in range(1,40,2))
    Am = sum(ts[j]/(j*j) for j in range(1,40,2))
    B = sqrt(2/pi*(1-1/p**2)*(1-a/p+1/p))
    phi = atan2(-a/p,1-1/p)/2
    return A, Am, B, phi


def cutoff(x):
    if x <= .5:
        return 1.
    if x >= 1:
        return 0.
    f = exp(-1/(1-x))
    g = exp(-1/(x-.5))
    return f/(f+g)


def integral():
    f = lambda x: (cutoff(x)-1)/x
    n = 1000
    return (f(.5)+f(1)+sum((2 if i%2==0 else 4)*f(.5+.5*i/n)
                            for i in range(1,n)))/(6*n)


def asymptotic(p,a,N,constant):
    c,l,_ = coefficients(p,a,N)
    A,Am,B,phi = constants(p,a)
    errors = []
    for k in range(N-3,N+1):
        if Am>A:
            main = (-1)**k*B*sqrt(Am)*exp(2*sqrt(k*Am))/(sqrt(2*pi)*k)
        elif not a and k%2:
            continue
        else:
            main = B*sqrt(A)*exp(2*sqrt(k*A))*cos(phi-pi*k/2)/(sqrt(pi)*k)
        errors.append(abs(c[k]/main-1))
    gamma = 0.5772156649015328606
    smooth = fsum(l[k]*cutoff(k/N) for k in range(N+1))+.5*(log(N)+gamma+constant)
    return max(errors), abs(smooth-log(sqrt(2)*B)), tail(p,a,c)

# Sparse truncated series in Z = p^(-s) at fixed T = p^(-2w).
class Series:
    order = 12

    def __init__(self, d):
        if not isinstance(d,dict):
            d = {0:Fr(d)}
        self.d = {k:Fr(v) for k,v in d.items() if v and k <= self.order}

    def __add__(self, other):
        if not isinstance(other,Series):
            other = Series(other)
        d = self.d.copy()
        for j,b in other.d.items():
            d[j] = d.get(j,0)+b
        return Series(d)

    __radd__ = __add__

    def __neg__(self):
        return Series({i:-a for i,a in self.d.items()})

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        if not isinstance(other,Series):
            other = Series(other)
        d = {}
        for i,a in self.d.items():
            for j,b in other.d.items():
                if i+j <= self.order:
                    d[i+j] = d.get(i+j,0)+a*b
        return Series(d)

    __rmul__ = __mul__

    def __pow__(self, j):
        assert j >= 0
        val = Series(1)
        for _ in range(j):
            val = val*self
        return val

    def reciprocal(self):
        assert self.d[0] == 1 and min(self.d) == 0
        v = 1-self
        term = res = Series(1)
        while term.d:
            term *= v
            res += term
        return res

    def coefficients(self,n):
        assert min(self.d,default=0) >= 0
        return [self.d.get(j,0) for j in range(n+1)]


def simultaneous(p,a,T,n):
    Z = Series({1:1})
    lam = Fr(1,p)
    Y = p*T*Z
    q = p*p*T*Z**2
    R = Series({-1:lam})
    t0 = Series(0)
    t1 = P = Q = prefix = Series(1)
    g = ref = Series(0)
    for j in range(n//2+2):
        g += t1*P
        ref += t1*Q
        P *= (1-Z*q**j)*(1-Y*q**j)
        Q *= (1-R*q**j)*(1-Z*q**(j+1))
        u = q*lam*(a+q**(j+1)*(1-lam+lam*(1+q)*q**j))
        w = (1-q**(j+1))*(1+lam*q**(j+1))*(1-lam**2*q**(2*j+3))
        t0,t1 = t1,(u*t1-lam*q**2*t0)*w.reciprocal()
        prefix *= (1-q**(2*j+1))*(1-lam**2*q**(2*j+3))
    h = prefix*g
    hr = prefix*ref
    for j in range(n//2+1):
        h *= ((1-q**(2*j+1)*Z**2)*(1-q**(2*j+1)*Y**2)).reciprocal()
        # (1-T) at the reflected argument was cancelled before evaluation.
        hr *= ((1-T*q**(2*j+2))*(1-q**(2*j+3)*Z**2)).reciprocal()
    C = (1-Z**2)*(1-p*Z**2).reciprocal()
    J = (1-T)*(1-Fr(a,p+1)*Z-C)*h+C*hr
    return h.coefficients(n), J.coefficients(n)


def check_series(p,a):
    n = 8
    primitive = simultaneous(p,a,Fr(0),n)
    assert primitive == ([1]+[0]*n,[1,Fr(-a,p+1)]+[0]*(n-1))
    assert simultaneous(p,a,Fr(1),n)[1] == coefficients(p,a,n)[2]
    for T in (Fr(2),Fr(1,3)):
        left = simultaneous(p,a,T,n)
        right = simultaneous(p,a,1/(p*p*T),n)
        for u,v in zip(left,right):
            assert u == [(p*T)**j*x for j,x in enumerate(v)]



def tail(p,a,c):
    A,Am,B,phi = constants(p,a)
    top = max(A,Am)
    hs = traces(p,a,80)
    errs = []
    for k in range(len(c)-4,len(c)):
        v = 2*sqrt(top/k)-1.5*log(k)/k
        terms = []
        for j in range(1,1001):
            x = exp(-v*j)
            r = hs[j]/p**j if j <= 80 else 0
            terms.append(-((1+p**(-2*j))*x*x/(1+x*x)+r*x/(1+x))/j)
        actual = exp(fsum(terms))-fsum(c[j]*exp(-v*j) for j in range(k))
        base = B*sqrt(top/pi)*exp(2*sqrt(top*k)-k*v)/k
        if Am>A:
            factor = (-1)**k/(2*sqrt(2))
        else:
            factor = cos(phi-pi*k/2-pi/4)/sqrt(2)
        errs.append(abs(actual/(base*factor)-1))
    return max(errs)

if __name__ == "__main__":
    print("exceptional pairs", classification())
    constant = integral()
    for p,a in ((3,3),(5,4),(7,3),(11,0),(19,1),(101,-1)):
        check_series(p,a)
        growth, mass, err = asymptotic(p,a,384,constant)
        assert growth < .15 and mass < .0006 and err < .18
        print("trace pair, max relative saddle discrepancy, log discrepancy, max relative tail discrepancy",
              (p,a), "%.6f"%growth, "%.7f"%mass, "%.6f"%err)
    print("six normalized series comparisons passed through depth eight")
