"""Coverage and replay of the odd-index sieve at conductor 389.

With no arguments, check the manifest and count its candidates independently.
Only a replay runs the local rank tests.
"""
import argparse
import hashlib
import subprocess
import sys
from math import isqrt
from pathlib import Path
from struct import Struct

if not __debug__:
    raise RuntimeError("run with assertions enabled")
ROOT = Path(__file__).resolve().parent
TABLE = ROOT/"dyadic-sieve-ranges.tsv"
GENERATOR = ROOT/"dyadic-sieve-local.py"
CUTOFF = 3_633_047_000
SHORT = 42_882
SIZE = 100_000_000
ROW = Struct("<Qi")
FIELDS = "lo hi primes direct alternate auxiliary unresolved traces_sha256 output_sha256".split()
FINISH = "Verified trace supply and checked local ranks."


def count_classes(n):
    """Primes through n in the 16 odd residue pairs modulo 64."""
    assert n>=3
    r = isqrt(n)
    residues = range(1,32,2)
    # Distinct floor quotients in decreasing order, including every m<=r.
    vals = [n//j for j in range(1,n//(r+1)+1)]+list(range(r,0,-1))
    counts = {}
    for m in vals:
        k,u = divmod(m,64)
        counts[m] = [2*k+(a<=u)+(64-a<=u)-(a==1) for a in residues]
    for p in range(3,r+1,2):
        if counts[p]==counts[p-1]:
            continue
        inv = pow(p,-1,64)
        take = [min((a*inv)%64,(-a*inv)%64)//2 for a in residues]
        assert len(set(take))==16
        before = counts[p-1]
        for m in vals:
            if m<p*p:
                break
            smaller = counts[m//p]
            old = counts[m]
            counts[m] = [v-(smaller[j]-before[j]) for v,j in zip(old,take)]
    return counts[n]


def prime_totals():
    # Check the sieve on exact squares and incomplete final blocks first.
    for n in (3,9,31,63,64,65,121,169,961,4096):
        v = [0]*16
        for p in range(3,n+1,2):
            if all(p%q for q in range(3,isqrt(p)+1,2)):
                v[min(p%64,(-p)%64)//2] += 1
        assert count_classes(n)==v
    a = count_classes(CUTOFF-1)[0]
    b = count_classes(SHORT-1)[15]
    print("independent counts",a,b,"total",a+b,flush=True)
    return a+b


def intervals():
    return [(max(2,i), min(CUTOFF,i+SIZE)) for i in range(0,CUTOFF,SIZE)]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def receipt(i, seed, output):
    """Require every progress line and the completion marker from the C++ verifier."""
    lo,hi = intervals()[i]
    lines = output.decode("ascii").splitlines()
    assert lines[-1]==FINISH
    prev = (0,)*5
    stops = list(range(lo+10_000_000,hi,10_000_000))+[hi]
    for line,stop in zip(lines[:-1],stops,strict=True):
        words = line.split()
        assert words[:3]==["range",str(lo),str(stop)]
        assert words[3::2]==FIELDS[2:7]
        v = tuple(map(int,words[4::2]))
        assert len(v)==5 and all(a<=b for a,b in zip(prev,v))
        assert v[0] > 0 and all(x<=v[0] for x in v[1:])
        assert v[3]==int(lo<=127<stop) and v[4]==0
        prev = v
    assert len(seed)==prev[0]*ROW.size
    return (lo,hi,*prev,digest(seed),digest(output))


def read_receipt(folder,i):
    seed = (folder/f"traces-{SIZE*i}.bin").read_bytes()
    output = (folder/f"local-{i}.out").read_bytes()
    return receipt(i,seed,output)


def table():
    header,*rows = TABLE.read_text().splitlines()
    assert header.split("\t")==FIELDS
    counts = []
    for line,(lo,hi) in zip(rows,intervals(),strict=True):
        cells = line.split("\t")
        assert len(cells)==len(FIELDS)
        vals = tuple(map(int,cells[:7]))
        assert vals[:2]==(lo,hi) and vals[2]>0
        assert all(0<=x<=vals[2] for x in vals[3:])
        assert vals[5]==int(lo<=127<hi) and vals[6]==0
        for d in cells[7:]:
            assert len(d)==64 and bytes.fromhex(d).hex()==d
        counts.append((*vals,*cells[7:]))
    return counts


def run(verifier,i):
    lo,hi = intervals()[i]
    args = [str(lo),str(hi)]
    # The largest trace supply is below 5 MB. Only this block is kept.
    seed = subprocess.check_output([sys.executable,"-B",str(GENERATOR),*args])
    output = subprocess.check_output([str(verifier.resolve()),*args],input=seed)
    return receipt(i,seed,output)


def probe(verifier,cases):
    """Identify the alternate checks by running the published verifier on singletons."""
    for p in cases:
        args = [str(p),str(p+1)]
        seed = subprocess.check_output([sys.executable,"-B",str(GENERATOR),*args])
        q,a = ROW.unpack(seed)
        assert p==q
        output = subprocess.check_output([str(verifier.resolve()),*args],input=seed)
        expected = (f"range {p} {p+1} primes 1 direct 0 alternate 1 auxiliary 0 unresolved 0\n"
                    f"{FINISH}\n")
        assert output.decode("ascii")==expected
        print("alternate",p,"trace",a,flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--replay",type=Path,metavar="VERIFIER",
                       help="generate traces and rerun the selected ranges")
    group.add_argument("--receipts",type=Path,metavar="FOLDER",
                       help="compare existing traces and outputs with the table")
    group.add_argument("--probe",type=Path,metavar="VERIFIER",
                       help="recheck the listed alternate additions separately")
    parser.add_argument("--block",type=int,choices=range(len(intervals())),metavar="INDEX",
                        help="optional single range number from 0 to 36")
    args = parser.parse_args()
    if args.block is not None and not (args.replay or args.receipts):
        parser.error("--block requires --replay or --receipts")
    expected = table()
    totals = tuple(sum(row[j] for row in expected) for j in range(2,7))
    assert totals==TOTALS
    print("manifest totals",dict(zip(FIELDS[2:7],totals)),flush=True)
    if args.probe:
        from runpy import run_path
        cases = run_path(str(ROOT/"dyadic-sieve-division.py"))["CASES"]
        assert len(set(cases))==len(cases)==totals[2]
        for lo,hi,_,_,alt,*other in expected:
            assert sum(lo<=p<hi for p in cases)==alt
        probe(args.probe,cases)
    elif args.replay or args.receipts:
        blocks = range(len(expected)) if args.block is None else [args.block]
        for i in blocks:
            found = run(args.replay,i) if args.replay else read_receipt(args.receipts,i)
            assert found==expected[i], (i,found,expected[i])
            print("matched",i,*found[:7],flush=True)
    else:
        assert prime_totals()==totals[0]
        print("Checked manifest and coverage only. Use --replay to run local tests.")


TOTALS = (10_833_484,36,6,1,0)
if __name__=="__main__":
    main()
