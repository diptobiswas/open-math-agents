"""Approximate the two unconstrained good paths after fixing one or two terminals."""
from bisect import bisect_left
from fractions import Fraction as F
from functools import cache
from semiprime_path_pairs import endpoints,tail,predecessor
from semiprime_localized_prefixes import options,ceiling
from semiprime_last_path import exit_bound,oddpart,prefixes
from semiprime_support_census import prime
from semiprime_core_envelope import bounds
from three_exceptional_frontier import possible_powers,root_paths,ratio

C=2_000_000
MAX_SECOND=100_000_000
OMITTED=ratio(1<<60)*ratio(10**15)**2


def upper2(T,vals,info,blocked,common):
    cap=F(1);tested=0
    for i in range(bisect_left(vals,T)-1,-1,-1):
        a=vals[i]
        if (a*common)**2<=cap:break
        sa,qa=info[a]
        if sa&blocked:continue
        ha=a*(ceiling(qa,C) if qa else common)
        used=sa|blocked
        for j in range(min(i,bisect_left(vals,T/a)-1),-1,-1):
            b=vals[j]
            if ha*b*common<=cap:break
            sb,qb=info[b]
            if sb&used:continue
            hb=b*(ceiling(qb,C) if qb else common)
            cap=max(cap,ha*hb);tested+=1
    return cap,tested


def fixed_second(lo,T,x,blocked):
    # Need at least lo from y and its own path. Its terminal base is <=MAX_SECOND.
    H=min(MAX_SECOND,int(2/(lo-1))+1)
    out=set()
    for y,b in possible_powers(H):
        if y<=x or b in blocked:continue
        for g,v in root_paths(b):
            if v&blocked or ratio(y)*g<lo or ratio(y)*g>=T:continue
            out.add((y,b,g,v))
    if H==MAX_SECOND:return out
    min_path=lo/ratio(H)
    assert min_path>1
    cutoff=16
    while exit_bound(cutoff)>=min_path:cutoff*=2
    seen=set()
    def visit(b,g,v):
        key=b,g,v
        if key in seen or g>=T or oddpart(b-1)>MAX_SECOND:return
        seen.add(key)
        y=b
        while y<=MAX_SECOND:
            if y>max(x,H) and not prime((y+1)//2) and lo<=ratio(y)*g<T:
                out.add((y,b,g,v))
            y*=b
        e=1
        while True:
            q=(1+b**e)//2;c=oddpart(q-1)
            if 2*c+1>MAX_SECOND or g*F(4*c,4*c-3)*ratio(H)<lo:break
            if q>5 and q not in blocked and q not in v and prime(q):
                visit(q,g*F(2*q,2*q-1),v|{q})
            e*=2
    for q in endpoints(cutoff):
        if q in blocked:continue
        for g,v,_ in prefixes(q,blocked):
            visit(q,g,v)
    return out


def scan():
    good,_=bounds(4,6,12)
    assert OMITTED*good*F(10,9)*F(6,5)*ratio(7)*ratio(11)<2
    assert OMITTED*good*F(4,3)*ratio(5**4)*ratio(7)*ratio(11)<2
    assert OMITTED*good*F(8,5)*ratio(51)**2<2
    end=endpoints(C);common=tail(C,1)
    vals,info=options(end,set(),C)
    total=0;unresolved=[]
    for e5 in (1,2):
        sm=F(4,3)*ratio(5**e5)
        for x,p in possible_powers(50):
            if (1+5**e5)*(1+x)%9==0 or OMITTED*good*sm*ratio(x)**2<2:continue
            for g,blocked in root_paths(p):
                T=2/(sm*ratio(x)*g)
                if T<=1:continue
                cap,_=upper2(T,vals,info,blocked,common)
                lo=T/(OMITTED*cap)
                assert lo>1
                cand=fixed_second(lo,T,x,blocked)
                count=0;before=len(unresolved)
                for y,b,f,vertices in cand:
                    if (1+5**e5)*(1+x)*(1+y)%9==0:continue
                    target=T/(ratio(y)*f)
                    if target<=1:continue
                    cap,_=upper2(target,vals,info,blocked|vertices,common)
                    if cap*OMITTED>=target:
                        unresolved.append((e5,x,p,y,b,g,f,tuple(sorted(blocked|vertices)),target,cap))
                    count+=1
                total+=count
                print('5 exponent',e5,'first power',x,'short vertices',sorted(blocked),'second candidates',count,
                      'unresolved',len(unresolved)-before,flush=True)
    print('total',total,'unresolved',len(unresolved),flush=True)
    return unresolved

if __name__=='__main__':
    import json
    rows=scan()
    with open('four-exceptional-pairs.json','w') as f:
        json.dump([[str(x) if isinstance(x,F) else x for x in row] for row in rows],f)
