"""Supply candidate traces for the local divisibility check at conductor 389."""
import sys
from struct import Struct
from cypari2 import Pari


def run(start=2, stop=3_633_047_000):
    """Write little-endian prime and trace pairs for start <= p < stop."""
    assert 2 <= start < stop <= 3_633_047_000
    pari = Pari()
    pari.allocatemem(128 << 20, silent=True)
    pari("default(nbthreads,1); ec=ellinit([0,1,1,-2,0])")
    row = Struct("<Qi")
    size = 1_000_000
    for a in range(start, stop, size):
        b = min(a+size, stop)-1
        entries = pari(f"apply(q->[q,ellap(ec,q)],select(q->q%64==1||"
                       f"q%64==63||(q<42882&&(q%64==31||q%64==33)),"
                       f"primes([{a},{b}])))")
        data = bytearray()
        for q,t in entries:
            q,t = int(q),int(t)
            assert t*t <= 4*q
            data.extend(row.pack(q,t))
        sys.stdout.buffer.write(data)
        sys.stdout.buffer.flush()



def matrix():
    from pathlib import Path
    from runpy import run_path
    from math import lcm
    g = run_path(str(Path(__file__).resolve().with_name("dyadic-rank-thirty-three.py")))
    multiplier = tuple(z+g["zero16"] for z in g["delta"])
    def rotation_trace(v):
        w = g["rotated"](v)
        x,y = g["complex_mul"](multiplier,w,g["mul"])
        return g["scale"](x,2)
    cols = [rotation_trace(tuple(int(k==j) for k in range(32))) for j in range(32)]
    d = lcm(*(x.denominator for v in cols for x in v))
    assert (d & (d-1))==0
    print("// Columns of",d,"times the rotation trace on b times the 32 basis monomials.")
    print("constexpr int rotation[32][32] = {")
    for j,v in enumerate(cols):
        assert all((i//16==j//16 or not v[i]) and abs(v[i]*d)<100000 for i in range(32))
        print("    {"+",".join(str(int(a*d)) for a in v)+"},")
    print("};")

if __name__ == "__main__":
    if sys.argv[1:]==["--matrix"]:
        matrix()
    else:
        run(*map(int,sys.argv[1:]))
