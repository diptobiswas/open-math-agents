"""Close the four-exception case with a non-simple power at 3."""
from bisect import bisect_left
from fractions import Fraction as F
from itertools import combinations,product
from math import prod
from semiprime_core_envelope import bounds
from semiprime_path_pairs import endpoints,tail
from semiprime_localized_prefixes import options
from three_exceptional_frontier import ratio,possible_powers,root_paths
from three_exceptional_exact import terminal_search
from four_exceptional_forced_starts import upper_one

def verify():
    G,_=bounds(4,6,12)
    binary=ratio(2**16)
    large=ratio(1000)
    # 7, 11 and 17 are the least three distinct exceptional exact powers.
    assert [x for x,_ in possible_powers(17)]==[7,11,17]
    assert binary*large*G*ratio(27)*ratio(5)*ratio(7)*ratio(11)*ratio(17)<2
    assert binary*large*G*ratio(9)*ratio(25)*ratio(7)*ratio(11)*ratio(17)<2
    sm=ratio(9)*ratio(5)
    cap=binary*large*G*sm
    assert cap*ratio(11)*ratio(17)*ratio(19)<2
    assert cap*ratio(7)*ratio(31)**2<2
    assert cap*ratio(7)*ratio(11)*ratio(1000)<2
    C=2_000_000
    vals,info=options(endpoints(C),set(),C)
    common=tail(C,1)
    powers=possible_powers(1000)
    exacts=possible_powers(501_000)
    count=0;residual=[];hits=[]
    for y,b in powers:
        if not 7<y<31:continue
        for z,f in powers:
            if z<=y or f in {7,b}:continue
            if cap*ratio(7)*ratio(y)*ratio(z)<2:break
            # None of the chosen three fixed terminals may oversupply an exact prime.
            exact=[9,5,7,y,z]
            def oversupplied(q):
                base=next(p for x,p in ((9,3),(5,5),(7,7),(y,b),(z,f)) if x==q)
                return prod(v+1 for v in exact)%(q*base)==0
            if any(oversupplied(q) for q in exact):continue
            for (a,A),(u,U),(v,V) in product(root_paths(7),root_paths(b),root_paths(f)):
                if A&U or A&V or U&V:continue
                used=A|U|V
                T=2/(sm*ratio(7)*ratio(y)*ratio(z)*a*u*v)
                if T<=1:continue
                count+=1
                ceiling=upper_one(T,vals,info,used,common)
                if ceiling*binary*large<T:continue
                M,seen,solutions=terminal_search(T,used,1000,exacts)
                residual.append((y,z,M,seen))
                hits.extend(solutions)
    print('fixed configurations',count,'exact terminal searches',len(residual),'states',sum(r[3] for r in residual),
          'largest recipient cutoff',max((r[2] for r in residual),default=0),'solutions',len(hits))
    assert not hits,hits
if __name__=='__main__':
    verify()
