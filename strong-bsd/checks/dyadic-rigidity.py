"""Numerical checks for the trace multipliers and relative densities."""
from fractions import Fraction as Q
from math import isqrt
if not __debug__:
    raise RuntimeError("run with assertions enabled")

primes = [p for p in range(239,12330) if p % 32 in (15,17)
          and all(p % d for d in range(2,isqrt(p)+1))]
assert len(primes) == 176
s8 = sum(Q(1,p**8-1) for p in primes)
s12 = sum(Q(1,p**12-1) for p in primes)
assert 4*(s8+s12)*10**18 < 1 and 8*s8*10**18 < 2

assert 164000**2 < 12330*1477**2
u = [1,-2]
for _ in range(158):
    u.append(-2*u[-1]-2*u[-2])
for j,v in enumerate(u):
    assert v == (1,-2,2,0)[j%4]*(-4)**(j//4)
    multiplier = v + (4*u[j-1] if j else 0)
    assert multiplier == (1,2,-6,8)[j%4]*(-4)**(j//4)
    assert all(multiplier%p for p in primes)
print(len(primes),"primes,",len(u),"trace multipliers")
print("bounds on relative failure densities",float(4*(s8+s12)),float(8*s8))
