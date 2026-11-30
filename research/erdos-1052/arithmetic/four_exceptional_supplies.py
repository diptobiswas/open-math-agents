"""Necessary valuation and path coverage conditions for fixed components."""
from itertools import combinations
from functools import lru_cache
from semiprime_path_pairs import predecessor
from flint import fmpz
@lru_cache(maxsize=32768)
def factors(x):
    return tuple((int(p),int(e)) for p,e in fmpz(x).factor())
def requirements(pairs,slots,a=None):
    powers={3:3,5:5}
    for x,p,used in pairs:
        powers[p]=x
        for _ in range(len(used)-1):
            y=2*p-1;p=predecessor(p)[0]
            assert p in used
            powers[p]=y
    supplies={}
    def add(x):
        for r,e in factors(x):
            if r>2:supplies[r]=supplies.get(r,0)+e
    for x in powers.values():add(x+1)
    if a is not None:add((1<<a)+1)
    required=[]
    for r,e in supplies.items():
        if r in powers:
            if r**e>powers[r]:return None
        else:required.append(r)
    chains={}
    for r in required:
        v=r;anc={v}
        while (row:=predecessor(v)):
            v=row[0]
            if v<=5 or v in powers or v in anc:break
            anc.add(v)
        chains[r]=anc
    for subset in combinations(required,slots+1):
        if all(u not in chains[v] and v not in chains[u] for u,v in combinations(subset,2)):
            return None
    return chains
