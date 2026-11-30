"""Check all larger partners of each selected input, with proven factorizations."""
import sys
from itertools import product
from math import prod
from flint import fmpz
def factor(x):
    fs = [(int(p), int(e)) for p,e in fmpz(x).factor()]
    assert prod(p**e for p,e in fs) == x
    assert all(fmpz(p).is_prime() for p,e in fs)
    return fs
def divisors(fs):
    return sorted(prod(t) for t in product(*[[p**e for e in range(k+1)] for p,k in fs]))
def numerator(ds):
    a=0
    for d in ds:
        a=a*d+1
    return a
start,end=map(int,sys.argv[1:])
checked=near=largest=0
for n in range(start,end+1):
    nf=factor(n)
    a=numerator(divisors(nf))
    f=dict(nf)
    for p,e in factor((a-1)//n): f[p]=f.get(p,0)+e
    assert prod(p**e for p,e in f.items())==a-1
    for es in product(*[range(e+1) for e in f.values()]):
        m=prod(p**e for p,e in zip(f,es))
        if m<=n:continue
        checked+=1
        largest=max(largest,m)
        tau=prod(e+1 for e in es)
        if tau*(m.bit_length()-1)>2*a.bit_length(): continue
        size=m**tau
        if size <= a*a < 4*size:
            near+=1
            if numerator(divisors([(p,e) for p,e in zip(f,es) if e]))==a:
                print("WITNESS",n,m,a,flush=True)
                sys.exit(2)
    if n%100==0:print("through",n,"candidates",checked,"size matches",near,flush=True)
print("FINISHED",start,end,"candidates",checked,"size matches",near,"largest",largest,flush=True)
