"""A cardinality lower bound on exceptional prime bases in a 3-free number."""
from fractions import Fraction as F
from itertools import product
from math import prod
from functools import lru_cache
from semiprime_support_census import prime,prime_power
from semiprime_path_pairs import endpoints
from three_exceptional_frontier import ratio

P=5000;LAYERS=9;INDICES=12
FIXED=(5,7,13,19)
EXPONENTS=((2,None),(1,2,None),(1,2,None),(1,2,None))
UPPER=(4,3,3,3)
def valuation(x,p):
    t=0
    while x%p==0:x//=p;t+=1
    return t

@lru_cache(maxsize=1)
def supplies():
    rows=[]
    for p in endpoints(P):
        if p in FIXED:continue
        xs=[];x=p
        while x<=P:
            if x%3==1 and not prime((x+1)//2):
                xs.append((x,tuple(valuation(x+1,r) for r in FIXED)))
            x*=p
        if xs:rows.append(xs)
    return rows

@lru_cache(maxsize=1)
def parts():
    layers=[];start=3
    for _ in range(LAYERS):
        band=[]
        for c in range(start,3*start,6):
            prices=[]
            for j in range(1,INDICES+1):
                q=(c<<j)+1;x=2*q-1
                if prime(q):
                    pp=prime_power(x)
                    if pp and pp[0]>5 and pp[0] not in FIXED:
                        prices.append((q,ratio(x)))
            band.append((ratio(c<<(INDICES+1)),prices))
        layers.append(band);start*=3
    return layers,start

@lru_cache(maxsize=256)
def good(k,full):
    layers,start=parts();G=F(1)
    for band in layers:
        vals=[tail*prod(v for q,v in prices if q not in full) for tail,prices in band]
        G*=prod(sorted(vals,reverse=True)[:k])
    return G/(1-F(3*k,4*start))

def maxbad(k,budget):
    # With zero budgets all affected exponents are removed. Dual multipliers
    # give rational upper bounds for the remaining global capacities.
    rows=[]
    for xs in supplies():
        choices=[(ratio(x),v) for x,v in xs if all(c is None or a<=c for a,c in zip(v,budget))]
        if choices:rows.append(choices)
    floor=ratio(P)
    def cost(prices):
        taxed=[]
        for xs in rows:
            best=max(g/prod(mu**a for mu,a in zip(prices,v) if a and mu>1) for g,v in xs)
            if best>floor:taxed.append(best)
        taxed.sort(reverse=True)
        return prod(taxed[:k])*floor**max(0,k-len(taxed))*prod(mu**a for mu,a in zip(prices,budget) if a)
    prices=[F(1)]*len(budget)
    # Any multipliers prove their own upper bound. A finite coordinate search
    # merely selects one and can be shortened without affecting soundness.
    for i,c in enumerate(budget):
        if not c:continue
        best=cost(prices);bestmu=F(1)
        for d in [30,60,120,240,480,960,1920,3840]:
            prices[i]=ratio(d);v=cost(prices)
            if v<best:best=v;bestmu=prices[i]
        prices[i]=bestmu
    return cost(prices)

def proof(k):
    champion=F(0);witness=None;count=0
    for es in product(*EXPONENTS):
        fixed=[(p,p**e) for p,e in zip(FIXED,es) if e is not None]
        shifts=prod(x+1 for _,x in fixed)
        budget=tuple(None if e is None else e-valuation(shifts,p) for p,e in zip(FIXED,es))
        if any(c is not None and c<0 for c in budget):continue
        full=frozenset(p for p,c in zip(FIXED,budget) if c==0)
        gains=prod(ratio(p**(e if e is not None else m)) for p,e,m in zip(FIXED,es,UPPER))
        spent=sum(1 for p,x in fixed if p>5 and not prime((x+1)//2))
        tot=ratio(65536)*gains*good(k,full)*maxbad(k-spent,budget)
        count+=1
        if tot>champion:champion=tot;witness=es
    print('exception budget',k,'cases',count,'largest upper gain in millionths',
          -(-champion.numerator*10**6//champion.denominator),'exponents',witness,flush=True)
    return champion

if __name__=='__main__':
    import sys
    assert proof(int(sys.argv[1]))<2
