"""Exact Gauss-Jordan inverse, applied to the original matrix."""
from fractions import Fraction as Q
from pathlib import Path
import sys
def score(n,mask):
    a=[[Q(mask>>abs(i-j)&1) for j in range(n)]+[Q(i==j) for j in range(n)] for i in range(n)]
    for i in range(n):
        row=next((j for j in range(i,n) if a[j][i]),None)
        if row is None:return None
        a[i],a[row]=a[row],a[i]
        d=a[i][i];a[i]=[x/d for x in a[i]]
        for j in range(n):
            if j!=i and (v:=a[j][i]):
                a[j]=[x-v*y for x,y in zip(a[j],a[i])]
    return sum(x*x for v in a for x in v[n:])
def check(file):
    for line in Path(file).read_text().splitlines():
        ns,cs,vs,ms,us=line.split()
        n,count,value,mask,units=int(ns),int(cs),Q(vs),int(ms),int(us)
        assert score(n,mask)==value
        if n<=8:
            xs=[q for m in range(1<<n) if (q:=score(n,m)) is not None]
            assert (max(xs),xs.count(max(xs)),len(xs))==(value,count,units)
        print(n,mask,value,flush=True)
if __name__=='__main__':check(sys.argv[1])
