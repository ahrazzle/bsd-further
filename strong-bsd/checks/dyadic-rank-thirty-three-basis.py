"""Exact check of an integral relative generator for the degree-64 field at 389."""
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
d = run_path(str(Path(__file__).resolve().with_name("dyadic-rank-thirty-three.py")))

# The basis is t^j w^k v^l at index j + 8*k + 16*l.
# x(Q) = numerator / denominator and (2y(Q)+1)/b = ordinate / denominator^2.
numerator = (
    276137, -258296, -89960, -475177, 154435, -45345, -234987, -380394,
    -19831, -23015, -54834, -159983, -103386, 17120, -151529, 92099,
    -242047, -329265, 656245, 591218, -227892, 405368, 532277, -399428,
    43724, 11190, 553684, -131369, -142286, 179450, -277637, -364769,
)
denominator = (
    -408646, 24150, 127516, -13868, 27384, -183040, -5959, 102030,
    158392, -114928, 178808, 142022, 91488, 139730, -96974, 69882,
    -14710, 192514, -157842, -37772, 167836, -62350, -219745, 110207,
    268854, -357580, -48228, -68646, 93852, -165935, 267966, 156755,
)
ordinate = (
    -3180818824296, 3487421290464, -4069777486256, 3261189622920,
    -1463196848846, 1622762237886, -198979692476, -1806113992754,
    -7596625445268, 6461706364808, -6579520312688, 2034707905654,
    -1014358868172, -1152224771954, 2317764639426, -4397201597464,
    3687043468896, -1177882463004, -875502841956, 1495667195918,
    -1200176905094, 2419306097780, -2699092738946, 3421286753542,
    2894484587088, 1917819461788, -2756630638954, 6332493473524,
    -5539733470536, 4896745472268, -4500289707414, 2499131207846,
)


def order(a):
    return min(32*((n & -n).bit_length()-1)+4*(i%8)+2*((i//8)%2)+i//16
               for i,n in enumerate(a) if n)


def generator():
    assert order(numerator)-order(denominator) == -23
    a = d["inv"](denominator)
    mul = d["mul"]
    return d["check"]((mul(numerator,a),mul(ordinate,mul(a,a))))


def determinant(rows):
    """Fraction-free elimination with row interchanges."""
    a = [list(row) for row in rows]
    n = len(a)
    sign, prev = 1, 1
    for i in range(n-1):
        j = next(j for j in range(i,n) if a[j][i])
        if i != j:
            a[i],a[j] = a[j],a[i]
            sign = -sign
        for row in a[i+1:]:
            for j in range(i+1,n):
                v,r = divmod(row[j]*a[i][i]-row[i]*a[i][j],prev)
                assert r == 0
                row[j] = v
        prev = a[i][i]
    return sign*a[-1][-1]


def trace_polynomials():
    # Work in the powers of T, using S_16(T)=0.
    s = [[2],[0,1]]
    for j in range(2,17):
        a = [0]+s[-1]
        for i,v in enumerate(s[-2]):
            a[i] -= v
        s.append(a)
    f = s[16]
    assert f[-1] == 1 and f[0] == 2 and all(x%2 == 0 for x in f[:-1])

    def product(a,b):
        z = [0]*31
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                z[i+j] += x*y
        for i in range(30,15,-1):
            for j,x in enumerate(f):
                z[i-16+j] -= z[i]*x
        return z[:16]

    u = [(s[13][i] if i<=13 else 0)-s[15][i] for i in range(16)]
    w = product(s[1],product(s[4],s[8]))
    assert w == [sum(s[j][i] for j in (3,5,11,13) if i<=j) for i in range(16)]
    assert product(u,w) == [2]+[0]*15
    for a,index in ((u,8),(w,8192)):
        matrix = [product(a,[0]*i+[1]) for i in range(16)]
        assert abs(determinant(matrix)) == index
    print("Trace polynomials multiply to two, indices 8 and 8192.")


def check():
    trace_polynomials()
    q = generator()
    p = d["point"]()
    add, tr = d["plus"], d["translate"]
    # T S_4 S_8 = S_3 + S_5 + S_11 + S_13. Advance only to S_13.
    seq = [add(p,p),tr(p)]
    for j in range(2,14):
        x,z = seq[-2]
        seq.append(add(tr(seq[-1]),(x,d["scale"](z,-1))))
    assert add(q,q) == add(add(seq[3],seq[5]),add(seq[11],seq[13]))
    print("Q has depth 23 and 2Q equals (S_3+S_5+S_11+S_13)P.")


if __name__ == "__main__":
    check()
