"""Check the natural-cutoff means and tilted factors by residue-class enumeration."""
from fractions import Fraction as F


def primes(bound):
    return [p for p in range(5, bound + 1)
            if all(p % j for j in range(2, p)) and p != 23]


def chi(a, p):
    b = pow(a, (p-1)//2, p)
    return -1 if b == p-1 else b


def check(p):
    # E: y^2 = x^3 - x + 1, bad primes 2 and 23. Include 3 in S.
    a = -sum(chi(j**3-j+1, p) for j in range(p))
    q = F(1, p)
    n = p+1-a
    omega = n*q/(1+q)**2
    m = {-1: 0, 1: 0, 0: 0}
    for d in range(1, p*p):  # residue 0 alone violates squarefreeness at p
        m[chi(d, p)] += 1
    assert m == {0: p-1, 1: p*(p-1)//2, -1: p*(p-1)//2}

    def b(z):
        return 1-q*omega-(1-omega)*z

    def alpha(z):
        return (1-q)*(1+q)**2 / ((1-q*z)*(1-q*z*z))

    def w(y, z, t):
        return b(y*z)/(1-y*t) if y else 1/(1+q)**2

    def raw(z, t):
        return sum(m[y] * w(y, z, t) / (p*p) for y in m)

    for z in (q, F(1,2), F(2,3), F(3,4)):
        for t in (q, z, F(1,3), F(3,5)):
            assert raw(z, t) == (1-q) * (b(z*t)/(1-t*t)+q/(1+q)**2)
        j2 = alpha(z*z) * b(z*z)
        corr = (1-q)/(1-q*z*z) * (1+q*(1-z*z)/((1+q)**2*b(z*z)))
        rhs = j2 * (1-z)/(1-z*z) * (1-q*z**4)/(1-q*z) * (1-q*z*z) * corr
        assert (1-z) * alpha(z) * raw(z,z) == rhs

    for z in (F(1,2), F(2,3), F(3,4), F(1)):
        t = q/z
        D = (1-q)/(1-t*t) + q/(1+q)**2
        prob = {y: m[y] * w(y, z, t) / (p*p) / raw(z,t) for y in m}
        assert prob[0] == q / ((1+q)**2*D)
        assert all(prob[y] == b(y*z)/(2*(1-y*t)*D) for y in (1,-1))
        assert raw(z, t) == (1-q)*D
        x = z*z
        tilted = sum(m[y] * w(y, z, t) * (1+x*(1 if y == 1 else -1))
                     for y in m) / (p*p)
        Qp = (1-q)*(1+q)**2*tilted
        assert Qp == (1-q*q)**2 * ((1-x)*D+x*b(z)/(1-t))
        Cp = (1-q*x)*(1-q*x*z)*(1-q*x*x*z*z)/(1-q*x/z) * (1-q*a*x*z+q*x*x*z*z)
        if z == 1:
            assert prob == {1: F(n, 2*(p+2)), -1: F(p+1+a, 2*(p+2)), 0: F(1,p+2)}
            assert Qp == Cp == (1-q)**2 * n*q


if __name__ == "__main__":
    ps = primes(100)
    for p in ps:
        check(p)
    print(len(ps), "primes,", 16*len(ps), "two-variable means,", 4*len(ps),
          "duplications,", 4*len(ps), "reflected laws and tilted products")
