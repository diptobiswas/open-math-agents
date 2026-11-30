"""Classify all bounded-terminal paths and test one unrestricted terminal."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations,product
from collections import Counter
from math import prod
from semiprime_path_pairs import endpoints,predecessor,tail
from semiprime_localized_prefixes import options
from semiprime_support_census import prime
from three_exceptional_frontier import root_paths,ratio
from four_exceptional_supplies import factors
from four_exceptional_forced_starts import known_start

C=100000
LARGE=1000
U=tail(C,1)
EPS=F(1,10**9)

@lru_cache(maxsize=1)
def all_prefixes():
    vals,info=options(endpoints(C),set(),C)
    return vals,info

def independent_paths(terminals):
    def go(i,used,exact):
        if i==len(terminals):
            yield frozenset(used),exact
            return
        r=terminals[i]
        for _,vertices in root_paths(r):
            if used&vertices or (set(terminals)-{r})&vertices:continue
            extra={}
            q=r
            for _ in range(len(vertices)-1):
                p,e=predecessor(q);extra[p]=e;q=p
            yield from go(i+1,used|vertices,{**exact,**extra})
    yield from go(0,set(),{})

@lru_cache(maxsize=65536)
def compatible(r,blocked):
    return frozenset().union(*(s for _,s in root_paths(r) if not s&blocked))

@lru_cache(maxsize=8192)
def forced_gain(r,blocked):
    incoming=max(g for g,s in root_paths(r) if not s&blocked)
    outgoing=max(g for g,_ in known_start(r,blocked,EPS))*(1+EPS)
    return incoming*outgoing

def proof(P, stop=9):
    from bisect import bisect_left
    vals,info=all_prefixes()
    counts=Counter();open_rows=[]
    def visit(terms,blocked,exact,lower):
        counts['nodes']+=1
        supply=Counter()
        for p,e in exact.items():
            for r,v in factors(p**e+1):
                if r>2:supply[r]+=v
        if any(supply[p]>e for p,e in exact.items()):
            counts['capacity']+=1;return
        lo={p:max(j,supply[p]) for p,j in lower.items()}
        req=set(supply)-set(blocked)-{3,5}
        if any(r not in compatible(s,blocked) and s not in compatible(r,blocked)
               for r,s in combinations(req,2)):
            counts['incompatible']+=1;return
        fixed=prod(ratio(p**e) for p,e in exact.items())
        if fixed>=2:
            counts['over']+=1;return
        top=F(2)/fixed
        # The rogue terminal and all unfinished components have gain >1
        # for the complete solution. The lower price of a path prefix
        # must therefore lie strictly below this remaining target.
        j=bisect_left(vals,top)-1
        while info[vals[j]][0]&blocked:j-=1
        path=vals[j]*U
        if req:path=min(path,*(forced_gain(r,blocked) for r in req))
        upper=ratio(1<<16)*ratio(LARGE)*path*prod(ratio(p**e) for p,e in lo.items())
        if upper<top:
            counts['upper']+=1;return
        candidates=[(p**e,p,e) for p,e in lo.items() if e<=stop]
        if not candidates:
            from second_exceptional_rogue import possible
            low=top/(ratio(1<<16)*prod(ratio(p**e) for p,e in lo.items()))
            if not possible(low,top,blocked,req):
                counts['decorated path']+=1;return
            remgain=prod(ratio(p**e) for p,e in lo.items())
            surviving=[]
            for a in (*range(16,51),None):
                if a is None:
                    if possible(top/(remgain*ratio(1<<51)),top,blocked,req):
                        surviving.append(None)
                    continue
                pays=Counter(supply)
                for r,v in factors((1<<a)+1):pays[r]+=v
                if any(pays[p]>e for p,e in exact.items()):continue
                deps=(set(pays)-set(blocked)-{2,3,5})
                if any(r not in compatible(v,blocked) and v not in compatible(r,blocked)
                       for r,v in combinations(deps,2)):continue
                exacttop=top/ratio(1<<a)
                if possible(exacttop/remgain,exacttop+F(1,10**26),blocked,deps):
                    surviving.append(a)
            if not surviving:
                counts['binary and terminal']+=1;return
            counts['open']+=1
            if len(open_rows)<30:open_rows.append((terms,sorted(blocked),exact,lo,sorted(req),float(top),float(upper),surviving))
            return
        _,p,e=min(candidates)
        rest={q:v for q,v in lo.items() if q!=p}
        if p not in terms or not prime((p**e+1)//2):
            visit(terms,blocked,{**exact,p:e},rest)
        visit(terms,blocked,exact,{**lo,p:e+1})
    small=endpoints(P)
    for size in range(4,len(small)+1):
        for terms in combinations(small,size):
            for blocked,edges in independent_paths(terms):
                counts['path systems']+=1
                visit(terms,blocked,edges,{p:1 for p in (3,5,*terms)})
    return counts,open_rows

if __name__=='__main__':
    import sys
    P=int(sys.argv[1]);lim=int(sys.argv[2]) if len(sys.argv)>2 else 9
    counts,rows=proof(P,lim)
    print('second-largest <=',P,'unrestricted terminal >',LARGE,'counts',dict(counts),flush=True)
    for row in rows:print(row,flush=True)

    assert not counts["open"], "Some cases remain unresolved."
