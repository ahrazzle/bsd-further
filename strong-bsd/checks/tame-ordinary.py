"""Check the ordinary Taylor coefficient at 11 using the branch moment file."""
from math import comb
from pathlib import Path
from contextlib import chdir
import runpy

HERE = Path(__file__).resolve().parent
p = 11
tools = runpy.run_path(str(HERE / "prime-selmer.py"))


def root(t):
    m = p**t
    alpha = -4
    for i in range(t):
        alpha = (-4-p*pow(alpha,-1,m)) % m
    assert (alpha*alpha+4*alpha+p) % m == 0
    return alpha


def direct(t,rows,n):
    q = p**n
    m = p**t
    ia = pow(root(t),-1,m)
    with chdir(HERE):
        edge = tools["read_table"]()

    def k(x,d):
        if x == 0:
            return 0
        while x % p == 0 and d % p == 0:
            x //= p
            d //= p
        return tools["backward_symbol"](x,d,edge)

    y0 = [k(x,q) for x in range(q)]
    y1 = [k(x,q//p) for x in range(q//p)]
    for b in range(1,p):
        prev = [k(b+p*x,q)-y1[x] for x in range(q//p)]
        a = [0]*t
        for x in range(q):
            e = (k(b+p*x,q*p)-y0[x]-ia*prev[x % (q//p)]) % m
            for j in range(t):
                a[j] += e
                e = e*x % m
        for j,v in enumerate(a):
            mod = p**min(n,t-j)
            assert (v*ia**n-rows[b][j]) % mod == 0, (b,j,v,rows[b][j],v*ia**n%mod)
    print(f"All {t*(p-1)} branch moments agree at depth {n}",flush=True)


def read(path):
    rows = {}
    for line in path.read_text().splitlines():
        b,*v = map(int,line.split())
        assert 0 < b < p and b not in rows
        rows[b] = v
    assert len(rows) == p-1
    t = len(rows[1])
    assert all(len(x) == t for x in rows.values())
    assert all(0 <= c < p**(t-j) for x in rows.values() for j,c in enumerate(x))
    assert 3 <= t <= 18
    return t,rows


def constants(t,rows):
    """Remove the common modular symbol supported at 0 and infinity."""
    m = p**t
    ia = pow(root(t),-1,m)
    deltas = {0:[0]*t, **rows}
    moments = []
    for j in range(t):
        s = sum(comb(j,i)*b**(j-i)*p**i*((moments[i] if i < j else 0)+deltas[b][i])
                for b in range(p) for i in range(j+1))
        moments.append((ia*s*pow(1-ia*p**(j+1),-1,m)) % m)
    assert moments[0] == 0 and not any(moments[1::2])
    return moments


def unit_part(i):
    v = 0
    while i % p == 0:
        i //= p
        v += 1
    return v,i


def log_unit(x,n):
    """log(x)/11 modulo 11^n for a unit x."""
    assert x % p
    m = p**n
    d = (1-x**(p-1))//p
    total = 0
    for j in range(1,2*n+6):
        v,l = unit_part(j)
        total -= p**(j-v-1)*pow(d,j,m)*pow(l,-1,m)
    return total*pow(p-1,-1,m) % m


def polynomial_log(b,t,n):
    m = p**n
    ans = [log_unit(b,n)]
    for j in range(1,t):
        v,l = unit_part(j)
        ans.append((-1)**(j-1)*p**(j-1-v)*pow(l*b**j,-1,m) % m)
    u = pow(log_unit(2,n),-1,m)
    return [x*u % m for x in ans]


def product_poly(x,y,m):
    return [sum(x[k]*y[j-k] for k in range(j+1)) % m for j in range(len(x))]


def analytic(t,rows):
    n = t-3
    assert n > 0
    m = p**n
    moments = constants(t,rows)
    sums = [0,0,0]
    for b in range(1,p):
        v = [(h+x) % m for h,x in zip(moments,rows[b],strict=True)]
        z = polynomial_log(b,t,n)
        polys = [[1]+[0]*(t-1),z,product_poly(z,z,m)]
        for i,poly in enumerate(polys):
            assert all(a*p**(t-j) % m == 0 for j,a in enumerate(poly))
            sums[i] += sum(a*x for a,x in zip(poly,v,strict=True))
    assert sums[0] % m == sums[1] % m == 0
    return sums[2]*pow(2*root(t),-1,m) % m


def direct_taylor(n,rows,t):
    """Independent finite sums from all units, using powers of 2 as labels."""
    m,q = p**n,p**(n+1)
    ia = pow(root(t),-1,m)
    with chdir(HERE):
        edge = tools["read_table"]()
    total = [0,0,0]
    a = 1
    for j in range((p-1)*m):
        assert (log_unit(a,n)-j*log_unit(2,n)) % m == 0
        k0 = tools["backward_symbol"](a,q,edge)
        k1 = tools["backward_symbol"](a%m,m,edge)
        for i in range(3):
            total[i] += comb(j,i)*(k0-ia*k1)
        a = 2*a % q
        if j+1 < (p-1)*m:
            assert a != 1
    observed = [v*pow(ia,n+1,m) % m for v in total]
    assert a == 1 and observed == [0,0,analytic(t,rows)%m]
    print("Taylor coefficients mod",m,observed)


def main():
    from argparse import ArgumentParser
    from subprocess import run
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--program",type=Path,help="recompute all stored moments")
    parser.add_argument("--depth",type=int,choices=(1,2,3,4),default=3)
    args = parser.parse_args()
    path = HERE / "tame-ordinary.txt"
    t,rows = read(path)
    assert t == 18
    if args.program:
        result = run([str(args.program.resolve()),str(t)],cwd=HERE,stdout=-1,check=True)
        assert result.stdout == path.read_bytes()
        print("All 180 branch moments reproduced.")
    direct(t,rows,args.depth)
    direct_taylor(min(3,args.depth),rows,t)
    c = analytic(t,rows)
    assert c == 832181069669838
    n = t-3
    m = p**n
    matrix = runpy.run_path(str(HERE / "tame-sigma.py"))["matrix"]
    F,u,s,G,det,e = matrix(n)
    assert u == root(n+2)
    assert e == (1-pow(u,-1,m))**2 % m
    ratio = c*pow(det*e,-1,m) % m
    assert ratio == 2
    print("precision",n,"coefficient",c,"normalized height determinant",det,
          "ordinary factor",e,"ratio",ratio,"mod",m,flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    main()
