"""Finite checks for the conductor 1088 example. Python 3.10+, standard library."""

from functools import cache
from itertools import product
from math import isqrt

# The curve at vertex i is y^2 = x^3 + x + b[i] over F_(5^7).
# The base-5 digits encode coefficients in increasing powers of T.
VERTICES = (
    16726, 65288, 43196, 44031, 47721, 40045, 60068, 47537, 12448, 77418,
    32547, 14243, 72747, 78060, 16650, 68973, 48380, 40488, 60472, 20630,
    31134, 46318, 55767, 75260, 40087, 68752, 69930, 54917, 14653, 1885,
    38101, 52871, 37768, 71805, 33500, 61559, 18203, 5203, 23467, 67680,
    45513, 1738, 23415, 55397, 31953, 56958, 48427, 70627, 40226, 54531,
    39980, 23315, 32688, 60535, 59711, 24912, 53865, 4478, 44652, 35348,
    11439, 14340, 26658, 2115, 43937, 49140, 55938, 53441, 34546, 19090,
)

# Each token gives a coefficient mod 5, then the Eisenstein factors a to m.
# F denotes the newform. Insert E_4 factors to make weight eight.
TERMS = """
2 1aa 4ab 2ac 1ad 3ae 4af 1ag 1ah 1aj 4ak 3al 1am 4be 3bf 2bg 3bh 2bj 2bl 1bm 2cd 2cf
1ch 4ci 3cj 2ck 2cm 1df 4dg 3di 2dj 1dk 1dl 4dm 1ef 3eg 2eh 1em 2fg 4fh 2fi 2fj 1fk
2fl 3fm 3gg 1gh 1gj 2gk 4gm 4hj 2hk 3hm 1ij 1ik 1il 2im 4jk 1jl 4jm 4kl 2km 1mm 2aaaa
1aaad 4aaae 1aaag 4aaah 4aaai 2aaaj 3aaam 1aabg 4aabh 4aacd 4aace 2aacf 2aach 1aaci
1aacj 3aack 1aacl 2aacm 4aade 2aadf 2aadg 3aadi 2aadk 1aadl 2aadm 4aaef 4aaeg 3aaeh
3aaei 2aaej 4aaek 4aael 3aaem 1aafg 1aafi 2aafj 1aafk 4aafl 3aafm 3aagg 3aagj 1aagk
2aagm 1aahj 3aahk 2aahl 3aahm 4aaij 3aail 4aaim 3aajk 3aajl 1aajm 1aakl 4aakm 4aalm
4aamm 2abcd 2abce 1abcf 1abch 3abci 3abcj 4abck 3abcl 1abcm 2abde 1abdf 4abdg 2abdh
4abdi 1abdk 3abdl 1abdm 2abef 3abeg 3abeh 4abei 1abej 2abek 2abel 4abem 2abfg 1abfh
3abfi 1abfj 3abfk 2abfl 4abfm 2abgh 1abgj 2abgk 4abgm 1abhj 1abhl 1abhm 2abij 4abil
2abim 4abjk 4abjl 3abjm 3abkl 2abkm 2ablm 2abmm 1aceg 4aceh 3acfg 2acfh 3acgi 1acgj
4acgk 3acgl 1acgm 2achi 4achj 1achk 2achl 4achm 3adeg 2adeh 4adfg 1adfh 2adgk 2adgl
3adgm 3adhk 3adhl 2adhm 1aegg 2aegh 2aegi 2aegj 4aegk 4aegl 2aegm 3aehi 3aehj 1aehk
1aehl 3aehm 4afgg 3afgh 2afgj 1afgk 3afgm 3afhj 4afhk 2afhm 4aggh 3aggi 4aggm 1aghi
3aghm 3agij 4agil 1agim 1agjl 3agjm 2agkl 4agkm 4agmm 2ahij 1ahil 4ahim 4ahjl 2ahjm
3ahkl 1ahkm 1ahmm 1bcde 4bcdf 2bcdh 4bcdi 3bcdk 1bcdl 3bcdm 3bcef 4bceg 3bceh 3bcei
4bcek 2bcel 3bcem 2bcfg 3bcfh 2bcfi 2bcfj 3bcfk 1bcfl 3bcgg 4bcgh 2bcgi 4bcgj 1bcgk
2bcgl 4bcgm 2bchi 3bchj 3bchk 2bchl 4bchm 4bcij 1bcik 2bcim 4bcjk 1bcjm 2bckm 3bclm
2bcmm 2bdef 2bdeg 1bdei 4bdej 1bdel 3bdem 1bdfg 2bdfh 2bdfi 2bdfj 3bdfk 1bdfl 3bdfm
1bdgg 3bdgh 3bdgk 3bdgl 2bdgm 2bdhi 3bdhj 3bdhk 3bdhm 2bdij 4bdik 3bdil 4bdim 2bdjm
1bdkl 2bdlm 1befh 1befm 1begh 3begi 3begj 1begk 1begl 3begm 2behi 4behj 3behk 3behl
1behm 4beik 1beil 3beim 4bejl 4bejm 2bekl 1bekm 3belm 2bemm 1bfgg 2bfgh 3bfgj 4bfgk
2bfgm 3bfhi 4bfhk 4bfhl 3bfhm 2bfij 3bfik 2bfil 4bfjk 3bfjl 2bfjm 1bfkl 4bfkm 4bflm
1bfmm 1bggh 3bggj 1bggk 1bggl 3bghi 4bghj 3bghk 3bghl 4bghm 2bgij 1bgil 4bgim 4bgjl
2bgjm 3bgkl 1bgkm 1bgmm 2bhik 1bhil 4bhim 3bhjk 4bhjl 2bhjm 1bhkl 3bhkm 1bhmm 1bijl
3bijm 1bikl 1bikm 1bimm 4bjkl 2bjmm 2bklm 2blmm 3bmmm 3cdei 4cdej 3cdem 4cdfi 1cdfj
4cdfk 2cdfm 2cdgg 1cdgh 1cdhi 3cdhk 3cdhl 4cdhm 1cdij 4cdik 4cdil 3cdim 3cdjk 4cdjm
4cdkm 2cdmm 3cefh 3cefj 1cefk 4cefl 1cefm 1cegg 3cegh 3cehi 2cehj 3cehk 2cehl 4cehm
4ceij 3ceik 2ceil 1ceim 2cejl 1cejm 3cekl 4cekm 3celm 1cemm 2cfgg 1cfgh 1cfhi 3cfhj
3cfhl 3cfhm 2cfij 1cfil 3cfim 4cfjk 1cfjl 2cfkl 1cfkm 2cfmm 1cggi 4cggj 4cggk 3cggl
3cghi 2cghj 2cghk 4cghl 2chil 1chjk 3chjl 4chkl 1chlm 1cijk 3cijl 4cikm 2cilm 3cjkm
2cjlm 3cklm 3ckmm 3clmm 1defh 2defi 3defj 2defk 2defl 3dehj 1dehl 1deil 3deim 3dejl
4dfgg 2dfgh 1dfhi 2dfhj 2dfhk 4dfhm 1dfij 1dfik 1dfim 1dfjk 2dfkm 3dfmm 2dggk 3dggl
1dghk 4dghl 1dhil 4dijl 3dikl 2dilm 4djlm 4dklm 4dlmm 4efgg 2efgh 4efhi 2efhj 2efij
3efik 2efjm 2efkm 2efmm 4ehil 4ehjl 2ehkl 1ehlm 1eijl 2eikl 4eilm 3ejkl 2ejlm 3eklm
4fggi 4fggk 2fghi 2fghk 1fhij 3fhjk 2fhjm 4fhkm 1fhmm 4fijk 3fijm 4fimm 3ggik 4ggjl
2ggkl 3gglm 4ghik 2ghjl 1ghkl 4ghlm 4hijl 1hikl 2hjkl 2hklm 3hlmm 4ijkl 2bF 1cF 4aaaF
4aabF 3aacF 1abcF 4ahkF 1bhkF
""".split()

DEGREES = [1, 2, 4, 8, 16, 32, 17, 34, 68, 136, 272, 544, 64]
N = 1088
BOUND = 1152


def cubic(x):
    return x**3 + x**2 - 25*x + 39


@cache
def trace(p):
    if p == 2:
        return 0
    squares = {x*x % p for x in range(p)}
    return p - sum(1 if u == 0 else 2 if u in squares else 0
                   for u in (cubic(x) % p for x in range(p)))


def add397(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    p = 397
    if x == u and (y + v) % p == 0:
        return None
    if x == u:
        slope = (3*x*x + 2*x - 25) * pow(2*y, -1, p) % p
    else:
        slope = (v - y) * pow(u - x, -1, p) % p
    w = (slope*slope - 1 - x - u) % p
    return w, (slope*(x-w) - y) % p


def check_curve():
    assert [trace(q) for q in (5, 11, 17, 19, 37, 397)] == [-4, -2, -1, -8, 8, -16]
    assert -151 % 8 == 1
    for q in (5, 11, 17, 19, 37):
        assert pow(-151, (q - 1)//2, q) == 1
    assert [(trace(q)**2 - 4*q) % 5 for q in (19, 37)] == [3, 1]
    reductions = []
    for x, y in ((-1, 8), (7, 16)):
        assert y*y == cubic(x)
        value = None
        for _ in range(46):
            value = add397(value, (x % 397, y))
        assert value and add397(add397(value, value), value) is None
        reductions.append(value)
    assert reductions == [(389, 58), (324, 131)]
    print("Independent reductions at 397 and residual tests at 19, 37 passed")


def verify_q_expansion():
    least = list(range(BOUND + 1))
    sigma = [0] * (BOUND + 1)
    for d in range(1, BOUND + 1):
        for i in range(d, BOUND + 1, d):
            sigma[i] += d
            if d > 1:
                least[i] = min(least[i], d)
    a = [0, 1]
    for i in range(2, BOUND + 1):
        p = least[i]
        j = i // p
        a.append(trace(p)*a[j] - (p*a[j//p] if j % p == 0 and N % p else 0))

    def x(d, i):
        if not i:
            return 1
        return sigma[i//d] if i % d == 0 else 0

    # Pack coefficients in radix 2^16. Inputs reduced to 0..4, no product carries.
    assert (BOUND + 1)*16 < 65536
    def encode(coeffs):
        return int.from_bytes(b''.join((v % 5).to_bytes(2, 'little') for v in coeffs),
                              'little')

    def decode(z):
        s = z.to_bytes(max(2*(BOUND+1), (z.bit_length()+7)//8), 'little')
        return [(s[2*i] + 256*s[2*i+1]) % 5 for i in range(BOUND+1)]

    linear = {'F': encode(a)}
    for symbol, d in zip('abcdefghijklm', DEGREES):
        k = 17 if d == 64 else 2
        linear[symbol] = encode(x(d, i) - k*x(k*d, i) for i in range(BOUND+1))

    @cache
    def monomial(word):
        if not word:
            return 1
        return encode(decode(monomial(word[:-1]) * linear[word[-1]]))

    result = [0] * (BOUND+1)
    for token in TERMS:
        assert len(token) in (1, 3, 5)
        c = int(token[0])
        for i, val in enumerate(decode(monomial(token[1:]))):
            result[i] += c*val
    assert not any(v % 5 for v in result)
    print(f"Weight 8 congruence through q^{BOUND} passed")


class Field(tuple):
    # Coefficients of T^7 + T^5 + 2 T^4 + 2 T^3 + 3 T^2 + 2 T + 2.
    modulus = (2, 2, 3, 2, 2, 1, 0)

    def __new__(cls, a):
        if isinstance(a, int):
            a = (a % 5, 0, 0, 0, 0, 0, 0)
        return super().__new__(cls, a)

    def __add__(a, b):
        return Field((x+y) % 5 for x, y in zip(a, Field(b)))

    __radd__ = __add__

    def __neg__(a):
        return Field(-x % 5 for x in a)

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return b + (-a)

    def __mul__(a, b):
        if isinstance(b, int):
            return Field(x*b % 5 for x in a)
        v = [0] * 13
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                v[i+j] += x*y
        for i in range(12, 6, -1):
            t = v[i] % 5
            if t:
                for j, y in enumerate(Field.modulus):
                    v[i-7+j] -= t*y
        return Field(x % 5 for x in v[:7])

    __rmul__ = __mul__

    def __pow__(a, m):
        assert m >= 0
        out = Field(1)
        while m:
            if m % 2:
                out = out*a
            m //= 2
            a = a*a
        return out


def check_cycle():
    gen = Field((0, 1, 0, 0, 0, 0, 0))
    assert gen**(5**7) == gen and gen**5 != gen
    assert all((u**7 + sum(v*u**i for i, v in enumerate(Field.modulus))) % 5
               for u in range(5))
    b = [Field((z // 5**j) % 5 for j in range(7)) for z in VERTICES]
    assert len({c*c for c in b}) == len(b) == 70
    for i, c in enumerate(b):
        assert 2*c*c != Field(1)
        root = 2*c - b[(i+1) % 70]
        assert root**3 + root + c == Field(0)
        assert (c*c)**5 == b[(i+60) % 70]**2
    elements = [Field(row) for row in product(range(5), repeat=7)]
    squares = {x*x for x in elements}
    cardinality = 1
    for x in elements:
        z = x*x*x + x + b[0]
        cardinality += 1 if z == Field(0) else 2 if z in squares else 0
    assert cardinality == 78268
    assert (5**7 + 1 - cardinality)**2 - 4*5**7 == -151*44**2
    reduced = [(a,v,c) for a in range(1,isqrt(151//3)+1) for v in range(-a,a+1)
               if (151+v*v) % (4*a) == 0 for c in [(151+v*v)//(4*a)]
               if a <= c and (v >= 0 or (abs(v) != a and a != c))]
    assert len(reduced) == 7
    assert 338595**2 + 18271*5069**2 == 4*2**33*17
    assert {(338595 + 5069*t)*pow(34,-1,5) % 5 for t in (2,3)} == {2,3}
    print("70 distinct vertices, trace -142, Frobenius shift 60 and norm identity passed")
    return b


def multiply(a, b):
    return tuple(sum(a[j]*b[i-j] for j in range(i+1)) for i in range(4))


def evaluate(b, vertex):
    # U_d = sqrt(2) B_d(v), with theta = sqrt(2) d/dv.
    def value(d):
        e = d % 17 == 0
        j = (d//17 if e else d).bit_length() - 1
        assert d == (17 if e else 1)*2**j
        g = [(-1)**j * b[(vertex+j+33*e) % 70]]
        for i in range(3):
            sq = sum(g[k]*g[i-k] for k in range(i+1))
            g.append((2*sq - int(i == 0))*d*pow(4*(i+1), -1, 5))
        return g

    factors = {}
    for tag, d in zip('abcdefghijklm', DEGREES):
        k = 17 if d == 64 else 2
        factors[tag] = tuple(a-k*z for a,z in zip(value(d),value(k*d)))

    @cache
    def monomial(word):
        if not word:
            return (Field(1), Field(0), Field(0), Field(0))
        if len(word) == 1:
            return factors[word]
        return multiply(monomial(word[:-1]), factors[word[-1]])

    num = [Field(0)]*4
    den = num.copy()
    for token in TERMS:
        target = den if token.endswith('F') else num
        word = token[1:].removesuffix('F')
        for i, val in enumerate(monomial(word)):
            target[i] += val*int(token[0])*2**(len(word)//2)
    assert den[0] != Field(0)
    inverse = den[0]**(5**7-2)
    r = []
    for i in range(4):
        r.append((-num[i]-sum(den[j]*r[i-j] for j in range(1,i+1)))*inverse)
    return 2*r[3]


def check_moment():
    b = check_cycle()
    traces = []
    for i in range(10):
        z = evaluate(b, i)
        val = sum(z**(5**k) for k in range(7))
        assert val == Field(val[0])
        traces.append(val[0])
    assert traces == [0,4,1,3,2,1,2,0,4,3]
    assert sum(traces) % 5 == 0
    assert sum(i*x for i,x in enumerate(traces)) % 5 == 4
    print(f"Orbit traces {traces}, total 0 and first moment 4 modulo 5")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without optimization so the assertions execute.")
    check_curve()
    verify_q_expansion()
    check_moment()
