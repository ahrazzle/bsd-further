"""Rational checks for the short character obstruction in dyadic-uniform.md."""
from fractions import Fraction as Q
from math import comb, factorial, isqrt

N = 389
B = N+1
A = 96
PI = Q(22, 7)
LOG2 = Q(694, 1000)
LOG2_LO = Q(693, 1000)


def exp_lower(x, n=48):
    return sum(x**j / factorial(j) for j in range(n+1))


def exp_upper(x, n=48):
    assert 0 <= x < n+2
    return exp_lower(x, n) + x**(n+1)/factorial(n+1)/(1-x/(n+2))


def constants():
    assert exp_lower(LOG2) > 2 and exp_upper(LOG2_LO) < 2
    assert exp_lower(Q(161, 100)) > 5 and exp_lower(Q(1)) > Q(27, 10)
    assert exp_lower(Q(4)) > 36 and exp_upper(Q(1, 2)) < Q(5, 3)
    assert exp_lower(Q(12)) > 2**17
    assert exp_lower(Q(15)) > 2**18 * Q(20, 3)
    assert exp_lower(Q(64, 10)) > 600
    assert exp_lower(Q(5)) > 100  # log a <= a/100+4
    assert exp_lower(Q(6)) > 389
    assert exp_lower(Q(11)) > (A+1)*(B+1)
    assert exp_lower(Q(19)) > B*270001
    assert Q(866, 1000)**2 < Q(3, 4)
    assert 4*Q(314, 100)*Q(866, 1000) > Q(1087, 100)
    assert exp_lower(Q(1087, 200)) > 200
    q = Q(1, 200)
    E4 = 1 + 480*q*(1+4*q+q*q)/(1-q)**4
    err = 24*q/(1-q)**2
    assert E4**3 * exp_upper(err) + 1 < exp_lower(Q(5))
    assert 2*PI+err < 7
    assert B*(LOG2+Q(161, 300))+2600 < 3100
    assert 6*LOG2 < Q(417, 100)


def coefficients(k):
    a = [0, 1]
    for n in range(2, k+1):
        p = next((d for d in range(2, isqrt(n)+1) if n % d == 0), n)
        if p != n:
            t = a[p]*a[n//p]
            if n % (p*p) == 0 and p != N:
                t -= p*a[n//(p*p)]
        elif p == 2:
            t = -2
        elif p == N:
            t = 1
        else:
            squares = {x*x % p for x in range(1, (p+1)//2)}
            t = 0
            for x in range(p):
                z = (4*x**3+4*x*x-8*x+1) % p
                if z:
                    t += -1 if z in squares else 1
        a.append(t)
    return a


def integrals():
    cutoff = 768
    a = coefficients(cutoff)
    scale = 1 << 88
    U = V = Q(0)
    for d in (1, N):
        b = Q(1087, 100*d)
        r = 1 / (1+b+b*b/2)
        u = scale
        for n in range(1, cutoff+1):
            u = (u*r.numerator+r.denominator-1)//r.denominator
            term = Q(u*a[n]**2, scale)
            U += term/n
            V += term*d*(1+n*b)/n**2
        # Bound the sums of r^n and n*r^n beyond the cutoff.
        tail = Q(u, scale)*r/(1-r)
        first = tail*(cutoff+1+r/(1-r))
        U += 4*first
        V += 4*d*(tail+b*first)
    assert U < 70 and V < 3030
    assert 2*PI*70/9 < 49
    assert 5*48+PI*3030/9 < 1300
    print("degree <= 48; logarithmic moment < 1300")


def siegel():
    for m, u, a, l, c in [(1000, 500, 19, Q(82, 100), 25),
                           (10**6, 270000, 28, Q(271, 1000), 100)]:
        s, t = m*(u-A+1), (m-B)*(u+1)
        assert s > t
        assert u*B + A*(B-1) < 2**(a-1)
        assert Q(u, m-B+1) < l
        assert (Q(3114*s, s-t)+19)/(m-B+1) < c
        if a == 19:
            assert 4*(l*(Q(417, 100)*27+45)+c+1) < 700
        else:
            assert 4*l*Q(417, 100) < Q(453, 100)
            assert 4*(l*45+c+1) < 460
    print("both auxiliary-polynomial ranges verified")


def small_levels():
    def moment(j):
        return sum(comb(j, i)*factorial(i)*Q(15**(j-i), 2**i)
                   for i in range(j+1))
    diag = 4*(moment(1)+3*moment(2)/4+moment(3)/8+moment(4)/192)
    off = Q(40, 3)*(30*10+9*40//8)
    assert diag < 3862 and diag+off < 8600
    assert Q(4*8600, 9) < 53**2 * 2*LOG2_LO
    print("primitive mean < 8600 for a <= 18")


def collision():
    # Numerical margins for the graph and the inert-prime sum.
    assert 3*Q(65, 2)*42+3+3*66 <= 100*43
    assert 3*195 < 600
    small = [3, 7, 11, 19, 23, 31, 53, 389]
    assert sum(LOG2*p.bit_length()/p for p in small) < 2
    assert (2+LOG2+4)/2+Q(1, 2)+2 < 6
    assert LOG2_LO/2-Q(1, 100) > Q(336, 1000)
    assert LOG2+Q(64, 10)+4 < 12
    assert (1-Q(1, 2**99))*LOG2_LO-Q(1, 1000)-Q(6, 100)-Q(12, 200) > Q(57, 100)
    assert Q(57, 100)*53**2 > 460
    assert Q(167, 100000)*53**2 > Q(453, 100)
    assert Q(453, 100)*99+460 < 53**2
    print("collision lower bound exceeds the division upper bound")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    constants()
    integrals()
    siegel()
    small_levels()
    collision()
