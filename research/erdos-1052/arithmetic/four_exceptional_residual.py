"""Separate the exact binary exponents in the final four-exception branches."""
from fractions import Fraction as F
from collections import Counter
from semiprime_path_pairs import endpoints,tail
from semiprime_localized_prefixes import options,upper3
from semiprime_path_triples import below3
from four_exceptional_pairs import upper2
from four_exceptional_forced_starts import upper_one,known_start
from four_exceptional_decorated import candidates,NeedsRefinement
from four_exceptional_supplies import requirements
from three_exceptional_frontier import ratio,possible_powers,root_paths
from three_exceptional_exact import terminal_search
C=2_000_000
def run(which):
    end=endpoints(C);vals,info=options(end,set(),C);common=tail(C,1)
    powers=possible_powers(501000);counter=Counter();missing=[]
    if which==0:
        fixed=[(7,7,frozenset({7,13}))];T=F(65,64)
    elif which==1:
        fixed=[(7,7,frozenset({7})),(31,31,frozenset({31,61}))];T=F(2135,2048)
    else:
        fixed=[(19,19,frozenset({19,37,73})),(31,31,frozenset({31,61,11}))];T=F(8833,8192)
    def go(T,pairs,remaining,a):
        used=frozenset().union(*(u for _,_,u in pairs));minimum=max(x for x,_,_ in pairs)
        req=requirements(pairs,remaining,a)
        if req is None:
            counter['valuation or required paths']+=1;return
        B=ratio(1<<(a if a else 26))
        lower=B if a else 1
        target=T/lower
        if target<=1:return
        if remaining==1:
            cap=upper_one(target,vals,info,used,common)
            if cap*B*ratio(max(minimum,1000))<T:return
            M,states,sol=terminal_search(T,used,max(minimum,1000),powers,
                fixed_binary=B if a else None,min_a=a if a else 26)
            counter['terminal searches']+=1;counter['terminal states']+=states
            if sol:missing.append((a,'solution',pairs,T,sol))
            return
        if remaining==2:
            other=upper_one(target,vals,info,used,common)
            cap=upper2(target,vals,info,used,common)[0]
        else:
            other=upper2(target,vals,info,used,common)[0]
            vs,inf=options(end,used,C)
            start=below3(target,vs,{u:p for u,(p,_) in inf.items()})[0]
            cap=upper3(target,vs,inf,C,start)[0]
        if req:
            # One whole path contains each required prime. Every predecessor
            # prefix is unique and every forward gain is in a certified bucket.
            eps=F(1,10**10)
            individual={}
            for r in req:
                backwards=max(g for g,v in root_paths(r) if not used&v)
                forward=max(g for g,_ in known_start(r,used,eps))*(1+eps)
                individual[r]=backwards*forward
                cap=min(cap,individual[r]*other)
            if remaining==2:
                from itertools import combinations
                for r,s in combinations(req,2):
                    if r not in req[s] and s not in req[r]:
                        cap=min(cap,individual[r]*individual[s])
        if remaining==2 and B*cap>=T and req:
            eps=F(1,10**17)
            for r in req:
                bound=F(0)
                for g,back in root_paths(r):
                    if back&used:continue
                    for h,forward in known_start(r,used|(back-{r}),eps):
                        value=g*h
                        if value>=target:continue
                        other_cap=upper_one(target/value,vals,info,used|back|forward,common)
                        bound=max(bound,value*(1+eps)*other_cap)
                cap=min(cap,bound)
        if B*cap>=T:
            missing.append((a,'bound',pairs,T,remaining));return
        limit=int(((1<<remaining)-1)/(T/(B*cap)-1))
        if limit<=minimum:return
        if T<=B*other and limit>1000000:
            missing.append((a,'wide',pairs,T,remaining,limit));return
        try:
            poss=candidates(T,B,other,remaining,minimum,limit,used)
        except NeedsRefinement as err:
            missing.append((a,'range',pairs,T,remaining,err.args[0]));return
        if remaining==3: print('binary',a,'second limit',limit,'candidate paths',len(poss),flush=True)
        counter['choices'+str(remaining)]+=len(poss)
        for y,p,g,v in sorted(poss):
            go(T/(ratio(y)*g),pairs+[(y,p,v)],remaining-1,a)
    for a in (16,18,20,22,24,None):
        go(T,fixed,4-len(fixed),a)
        print('branch',which,'binary',a,'counts',dict(counter),'unresolved',len(missing),flush=True)
    for row in missing[:40]:print(row,flush=True)
    print('remaining',len(missing),flush=True)
    import json
    with open('four-residual-unresolved-'+str(which)+'.json','w') as f:
        json.dump([[a,kind,[[x,p,sorted(v)] for x,p,v in pairs],str(goal),*extra] for a,kind,pairs,goal,*extra in missing],f,default=str)
    return missing
if __name__=='__main__':
    import sys
    import faulthandler
    faulthandler.dump_traceback_later(90,repeat=True)
    if run(int(sys.argv[1])):sys.exit(1)
