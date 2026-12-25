"""Checks for incidence-height-law.md. No value of BSD is assumed."""
from fractions import Fraction as Fr
from math import sqrt


def error_step(l, old, new, e):
    return l*((1+l)*(old-new)+(1+l*new)*(1-old)*e)/((1-l*l*new)*(1+l*old))


def exact():
    count = 0
    for p in (3, 5, 7):
        l = Fr(1, p)
        for t in (Fr(1, 9), Fr(1, 3), Fr(1, 2), Fr(2, 3), Fr(9, 10)):
            q = t*t
            h, e, v = [Fr(1)], Fr(0), Fr(1)
            for n in range(1, 11):
                z = v*q
                h.append(h[-1]*(1-l*v)/(1-z))
                s = sum(h[j]*h[n-j]*l**j for j in range(n+1))
                s2 = sum(h[j]*h[n-j]*l**j*q**(n-j) for j in range(n+1))
                e = error_step(l, v, z, e)
                beta = z*(1+l)**2/(1+l*z)**2
                assert 1-(1+l)*s2/((1+l*z)*s) == (1-beta)*(1-e)
                assert 0 <= e <= l*(1-q)/(1-l*l*q)
                assert 2*t*(1-l)*e <= (1-t)*(1-e)
                v = z
                count += 1
    print(count, "exact scalar and positivity checks")


def local(p, ap, t):
    l = 1/p
    q = t*t
    f = lambda x: 1-l*ap*x+l*x*x
    omega = f(1)/(1+l)**2
    weight = total = v = inert = 1.
    diff = c = e = 0.
    for _ in range(200000):
        z = v*q
        weight *= (t*(1-l*l*v)*(1-l*l*z*z)*f(v)
                   /((1-z)*(1-l*l*v*v)*f(l*q*v)))
        e = error_step(l, v, z, e)
        beta = z*(1+l)**2/(1+l*z)**2
        total += weight
        c += weight*(1-beta)*(1-e)**2
        diff += weight*(1-beta)*e*(1-e)
        inert += weight*(beta+(1-beta)*e*e)
        v = z
        if weight < 1e-18*total and z < 1e-14:
            break
        if total > 1e150:
            weight /= total
            diff /= total
            c /= total
            inert /= total
            total = 1.
    else:
        raise ArithmeticError("truncated weights did not reach the tolerance")
    diff /= total*omega
    c /= total*omega
    inert /= total
    assert inert > 0 and 2*t*(1-l)*diff <= (1-t)*c
    g = inert + 4*diff/(1+l)
    predicted = (1-t)*(1-l*t**3)**2/(f(t)*(1-l*t)**3*(1-l*q)*(1-l*q*q))
    r0 = g/predicted
    scaled = abs(r0-1)*p**1.5
    assert scaled < 15, (p, ap, t, scaled)
    return r0, c, g, scaled


def numeric():
    scaled, limits, count = 0, 0, 0
    for p in (3, 5, 7, 17, 101, 1009, 10007):
        l = 1/p
        for ap in (-int(2*sqrt(p)), 0, int(2*sqrt(p))):
            for t in (.05, .3, .6, .9, .98, .995, .999):
                r0, c, g, scale = local(p, ap, t)
                scaled = max(scaled, scale)
                count += 1
                if t == .999:
                    for depth in (0, 1, 2, 5, 12):
                        # Both projections unramified and split, hence U=0.
                        z = l/t
                        r = r0*(z**depth+(1-z**depth)*c*(1-t)/(t*g*(1-z)))
                        limits = max(limits, abs(r/(1-l*l)**2-1))
    assert limits < .03
    print(count, "diagonal sums, max scaled ordinary error", scaled)
    print("105 unramified split depth checks at t=.999, max limit error", limits)


if __name__ == "__main__":
    exact()
    numeric()
