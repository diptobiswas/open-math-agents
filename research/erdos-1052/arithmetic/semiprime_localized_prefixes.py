"""Local suffix ceilings after the last small recipient on each path."""
from bisect import bisect_left
from fractions import Fraction as F
from functools import cache
from semiprime_path_pairs import endpoints,predecessor,tail
from semiprime_last_path import oddpart
from semiprime_support_census import prime


@cache
def ceiling(q,cutoff,depth=5):
    common=tail(cutoff,1)
    best=F(1)
    e=1
    while True:
        r=(1+q**e)//2
        c=oddpart(r-1)
        bound=min(common,F(4*c,4*c-3))
        if bound<=best:
            return best
        if bound<1+F(1,10**19):
            return max(best,bound)
        if r>cutoff and prime(r):
            if not depth:
                return max(best,bound)
            value=(1+F(1,2*r-1))*ceiling(r,cutoff,depth-1)
            best=max(best,min(bound,value))
        e*=2


def options(end,blocked,C):
    vals={F(1):(frozenset(),0)}
    for q in end:
        if q in blocked:continue
        p=q
        used={q};g=F(1)
        while (pp:=predecessor(p)) and pp[0]>5 and pp[0] not in used and pp[0] not in blocked:
            src=pp[0];g*=F(2*p,2*p-1);used.add(src)
            value=frozenset(used),q
            if g in vals:assert vals[g]==value
            vals[g]=value;p=src
    return sorted(vals),vals


def upper3(T,vals,info,cutoff,initial):
    common=tail(cutoff,1)
    best=initial
    bestrow=None
    count=0
    sizes=[v*common for v in vals]
    for i in range(bisect_left(vals,T)-1,-1,-1):
        a=vals[i]
        if sizes[i]**3<=best:break
        sa,qa=info[a]
        ha=a*(ceiling(qa,cutoff) if qa else common)
        sub=T/a
        for j in range(min(i,bisect_left(vals,sub)-1),-1,-1):
            b=vals[j]
            if ha*sizes[j]**2<=best:break
            sb,qb=info[b]
            if sa&sb:continue
            hb=b*(ceiling(qb,cutoff) if qb else common)
            used=sa|sb
            stop=min(j,bisect_left(vals,sub/b)-1)
            for k in range(stop,-1,-1):
                if ha*hb*sizes[k]<=best:break
                c=vals[k]
                sc,qc=info[c]
                if sc&used:continue
                hc=c*(ceiling(qc,cutoff) if qc else common)
                upper=ha*hb*hc
                count+=1
                if upper>best:
                    best=upper;bestrow=[(x,q) for x,q in ((a,qa),(b,qb),(c,qc))]
    return best,bestrow,count

if __name__=='__main__':
    import sys
    from semiprime_path_triples import below3
    from three_exceptional_frontier import root_paths,ratio
    C=int(sys.argv[1])
    end=endpoints(C)
    for b in (7,19):
        for g,used in root_paths(b):
            T=F(5,4)/(ratio(b)*g)
            vals,info=options(end,used,C)
            best,_=below3(T,vals,{x:o[0] for x,o in info.items()})
            cap,rows,ct=upper3(T,vals,info,C,best)
            print('known chain',sorted(used),'target',T,'relative upper gap',float(1-cap/T),
                  'prefix triples tested',ct,'endpoints',rows,flush=True)
