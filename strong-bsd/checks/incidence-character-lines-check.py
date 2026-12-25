#!/usr/bin/env python3
"""Finite checks for the plane cubic additive series. No external packages."""
from fractions import Fraction as Fr
from itertools import product


def cubic(x, y, z):
    return x*(x-10*z)*(x-17*z)-y*y*z


def dot(m, x):
    return sum(a*b for a, b in zip(m, x))


def projective_solutions(p, levels):
    reps = [x for x in product(range(p), repeat=3)
            if next((t for t in x if t), 0) == 1 and cubic(*x) % p == 0]
    yield reps
    for k in range(1, levels):
        q = p**k
        new = []
        for x in reps:
            pivot = next(j for j, a in enumerate(x) if a % p)
            for a, b in product(range(p), repeat=2):
                d = [a, b]
                d.insert(pivot, 0)
                y = tuple(z+q*v for z, v in zip(x, d))
                if cubic(*y) % (q*p) == 0:
                    new.append(y)
        reps = new
        yield reps


def fourier_test(p, reps):
    # Average e(nX/q) over unit multiples by the change X -> uX.
    # The Ramanujan sum c_q(nX)/phi(q) is then exact.
    lines = ((1, 0, -1), (0, 1, 0), (0, 0, 1), (119, -24, 169))
    powers = [p**k for k in range(len(reps)+1) if p**k <= 32]
    phi = [q-q//p for q in powers]
    a = p+1-len(reps[0])
    tested = 0
    for m in lines:
        def A(k, h):
            if h < 0:
                return 0
            if k == 0:
                return 1
            def B(j):
                return Fr(sum(dot(x, m) % p**max(0, k-j) == 0
                              for x in reps[k-1]), p**k)
            if k == 1:
                extra = Fr(1, p*p)
            elif k == 2:
                extra = Fr(int(h >= 1), p)
            else:
                extra = A(k-3, h-2)
            return B(h)-B(h+1)/p+extra

        for k, q in enumerate(powers[1:], 1):
            def c(x):
                return q*int(x % q == 0)-(q//p)*int(x % (q//p) == 0)

            raw = [0]*(k+1)
            for X in product(range(q), repeat=3):
                weight = c(cubic(*X))
                z = dot(X, m)
                for h in range(k+1):
                    raw[h] += weight*c(z)
                    z *= p
            for h in range(k+1):
                coeff = Fr(raw[h], q**2*phi[k]**2)
                assert coeff == Fr(p, p-1)*(A(k, h)-A(k-1, h-1))
                if h == k and p in (3, 11):
                    assert coeff == [1, Fr(-a, p), Fr(1, p)][k % 3]
                tested += 1
    return tested


def residue_test(p, reps):
    # Lines x=z and y=0 have three distinct rational points. The first
    # avoids all singular reductions. The second meets all four.
    upper = len(reps)
    N = [None]+[Fr(len(xs), p**k) for k, xs in enumerate(reps, 1)]
    a = p+1-len(reps[0])
    bad = p in (2, 5, 7, 17)
    v = Fr(2*(p-a), p) if bad else N[1]
    assert all(N[k] == v for k in range(3, upper+1))
    K = 1+Fr(2, p-1)+Fr(a, p*(p-1))
    for m in ((1, 0, -1), (0, 1, 0)):
        H = [None]+[sum(dot(m, X) % p**k == 0 for X in xs)
                    for k, xs in enumerate(reps, 1)]
        # In the binary cubic one pair of roots can collide to depth e.
        # Beyond 2e the three neighborhoods are disjoint.
        e = ({2: 3, 3: 1}.get(p, 0) if m[0] else int(bad))
        assert upper >= 2*e+1 and H[-1] == 2*p**e+1
        Z0 = sum(Fr(H[k], p**k) for k in range(1, upper+1))
        Z0 += Fr(H[upper], (p-1)*p**upper)
        assert Z0 == Fr(3, p-1)
        if m[0] or not bad:
            # Smooth roots lift in the cubic independently of the line.
            hmax = upper-1
            Z = [Z0+sum(N[1:h+1]) for h in range(hmax+2)]
            for k, xs in enumerate(reps, 1):
                for b in range(1, k+1):
                    assert sum(dot(m, X) % p**b == 0 for X in xs) == p**(k-b)*H[b]
        else:
            # For y=0, when b>=h and h+b>=3, y^2 is zero modulo p^(h+b)
            # and there are p^h H_(h+b) lifts. Sum this infinite tail.
            hmax = upper//2-1
            Z = []
            for h in range(hmax+2):
                b0 = max(1, h, 3-h)
                value = sum(N[1:h+1])
                for b in range(1, b0):
                    value += Fr(sum(X[1] % p**b == 0 for X in reps[h+b-1]),
                                p**(h+b))
                value += Fr(2*p+1, (p-1)*p**(b0-1))
                Z.append(value)
            assert Z[0] == Z0
        W = []
        A = []
        for h in range(hmax+1):
            W.append(1+Fr(1, p*p)+Fr(int(h >= 1), p)+Z[h]-Z[h+1]/p
                     +(W[h-2] if h >= 2 else 0))
            A.append((p*(W[h]-(W[h-1] if h else 0))-1)/(p-1))
            if not bad:
                assert A[-1] == (K if h % 2 == 0 else 0)+(h+1)//2*v
        # Numerator (1-y)(1-y^2) V. Test the two evaluations with
        # the displayed truncation whenever enough levels are available.
        P = []
        for h in range(hmax+1):
            val = lambda k: A[k] if k >= 0 else 0
            P.append(val(h)-val(h-1)-val(h-2)+val(h-3))
        if hmax >= 4 or not bad:
            assert sum(P) == v
            assert sum(c*Fr(1, p)**k for k, c in enumerate(P)) == Fr(p+1, p)**2
        if not bad:
            assert P[0] == K and P[1] == v-K
        print("p", p, "line", m, "N levels", upper,
              "P coefficients tested", hmax+1, "first", str(P[0]))


if __name__ == "__main__":
    total = 0
    for p, levels in [(2, 11), (3, 7), (5, 5), (7, 4), (11, 3), (17, 3)]:
        reps = list(projective_solutions(p, levels))
        total += fourier_test(p, reps)
        residue_test(p, reps)
    print(total, "finite Fourier checks passed")
