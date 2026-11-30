"""Integer upper prices for large 3-free unitary perfect numbers."""
from functools import lru_cache
from itertools import product
from math import prod
from semiprime_path_pairs import endpoints,predecessor
from semiprime_support_census import prime,prime_power
from three_free_exception_budget import valuation

SCALE=10**10
LIMIT=120_000
LAYERS=12
BITS=13
def ceildiv(a,b):return (a+b-1)//b
def gain(x):
    # log(1+1/x)<=1/x-1/(2x^2)+1/(3x^3).
    return ceildiv(SCALE*(6*x*x-3*x+2),6*x**3)

@lru_cache(maxsize=1)
def large_bands():
    bands=[];start=3
    for _ in range(LAYERS):
        prices=[]
        for c in range(start,3*start,6):
            total=ceildiv(SCALE,c<<(BITS+1))
            for j in range(1,BITS+1):
                q=(c<<j)+1;x=2*q-1
                if x>LIMIT and prime(q):
                    pp=prime_power(x)
                    if pp and pp[0]>5:total+=gain(x)
            prices.append(total)
        bands.append(sorted(prices,reverse=True))
        start*=3
    return bands,start

def large(k):
    bands,start=large_bands()
    return sum(sum(B[:k]) for B in bands)+ceildiv(3*k*SCALE,4*start)

@lru_cache(maxsize=1)
def table():
    out=[]
    for p in endpoints(LIMIT):
        pr=predecessor(p)
        x=p;choices=[]
        while x<=LIMIT:
            if x%3==1:choices.append((x,gain(x),int(not prime((x+1)//2))))
            x*=p
        if choices:out.append((p,pr,choices))
    return out

def forced_start(row,known):
    return (row is None or row[0]<=5 or (row[0] in known and known[row[0]]!=row[1] and
            (known[row[0]] is not None or row[1]==1)))

@lru_cache(maxsize=150000)
def odd_factors(x):
    from flint import fmpz
    return tuple(int(r) for r,_ in fmpz(x).factor() if r>5)

def forced_owners(known, fixed, allowed):
    # A prime divides n if it is a selected base or divides its shifted
    # power. Allocate a forced path start to only one base that implies it.
    @lru_cache(maxsize=None)
    def starts(r):
        return r>5 and forced_start(predecessor(r),known)
    paid={r for p,x in fixed.items() for r in (p,*odd_factors(x+1)) if starts(r)}
    owner={}
    for p,choices in allowed:
        for x,_,_ in choices:
            for r in (p,*odd_factors(x+1)):
                if starts(r) and r not in paid and (r not in owner or x<owner[r][0]):
                    owner[r]=(x,p)
    def count(p,x):
        return sum(owner.get(r,(0,0))[1]==p for r in (p,*odd_factors(x+1)))
    return len(paid),count

def build(k,known):
    # None represents a missing or repeated prime. At 5 it represents
    # missing or exponent at least four; all exponents there are even.
    fixed={p:p**e for p,e in known.items() if e is not None}
    shifts=prod(x+1 for x in fixed.values())
    rem={p:e-valuation(shifts,p) for p,e in known.items() if e is not None}
    if any(v<0 for v in rem.values()):return None
    allowed=[(p,[(x,w,bad) for x,w,bad in choices
                  if all(valuation(x+1,r)<=v for r,v in rem.items())])
             for p,_,choices in table() if p not in known]
    if k>=1000:
        start_spent, start_count=forced_owners(known, fixed, allowed)
    else:
        start_spent=sum(1 for p in fixed if p>5 and forced_start(predecessor(p),known))
        start_count=lambda p,x:int(forced_start(predecessor(p),known))
    budgets=(k-sum(1 for p,x in fixed.items() if p>5 and not prime((x+1)//2)),
             k-start_spent,*rem.values())
    const=gain(65536)+sum(gain(x) for x in fixed.values())+sum(
        gain(p**(4 if p==5 else 2)) for p,e in known.items() if e is None)
    rows=[]
    for p,choices in allowed:
        rr=[]
        for x,w,bad in choices:
            v=(bad,start_count(p,x),*(valuation(x+1,r) for r in rem))
            if all(a<=b for a,b in zip(v,budgets)):rr.append((w,v))
        if rr:rows.append(rr)
    return budgets,const,rows

def evaluate(k,known,prices):
    parts=build(k,known)
    if parts is None:return 0
    budgets,const,rows=parts
    assert all(t>=0 for t in prices) and prices[0]>=gain(LIMIT)
    assert len(prices)==len(budgets)
    return const+large(k)+sum(c*t for c,t in zip(budgets,prices))+sum(
        max([0]+[w-sum(t*a for t,a in zip(prices,v)) for w,v in rr]) for rr in rows)

def choose(k,known):
    spec=build(k,known)
    if spec is None:return 0,()
    budgets,_,rows=spec
    # The exact replay checks the prices directly. The optimization uses
    # a small native coordinate search to keep the certificate generation fast.
    import ctypes as ct
    from pathlib import Path
    import subprocess,tempfile
    libfile=Path(tempfile.gettempdir())/'unitary-joint-prices-v1.dylib'
    source=Path(__file__).with_name('three_free_price_search.cpp')
    if not libfile.exists() or libfile.stat().st_mtime<source.stat().st_mtime:
        subprocess.run(['c++','-O2','-std=c++17','-shared','-fPIC',str(source),'-o',str(libfile)],check=True)
    dll=ct.CDLL(str(libfile))
    arr=ct.c_longlong
    d=len(budgets);data=[]
    for rr in rows:
        for w,v in rr:data.extend([w,*v])
        data.extend([-1]+[0]*d)
    buf=(arr*len(data))(*data);bb=(arr*d)(*budgets);oo=(arr*d)()
    dll.search.argtypes=[ct.c_int,ct.c_int,ct.POINTER(arr),ct.POINTER(arr),arr,ct.POINTER(arr)]
    dll.search(len(data)//(d+1),d,buf,bb,gain(LIMIT),oo)
    prices=tuple(oo)
    return evaluate(k,known,prices),prices

if __name__=='__main__':
    import sys
    k=int(sys.argv[1])
    print('uniform large good log price',large(k)/SCALE,flush=True)
    for exps in product((2,None),(1,None),(1,None),(1,None)):
        state=dict(zip((5,7,13,19),exps))
        score,prices=choose(k,state)
        print(exps,score/SCALE,prices,flush=True)
