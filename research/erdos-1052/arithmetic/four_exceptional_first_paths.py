"""Bound the second exceptional power using three free path gain estimates."""
from fractions import Fraction as F
from semiprime_core_envelope import bounds
from semiprime_path_pairs import endpoints
from semiprime_localized_prefixes import options,upper3
from semiprime_path_triples import below3
from three_exceptional_frontier import ratio,possible_powers,root_paths
from math import prod
C=2_000_000
def first(e5):
    B=ratio(65536);G=bounds(4,6,12)[0];sm=ratio(3)*ratio(5**e5)
    cap=B*ratio(1000)*G*sm
    assert cap*ratio(100)**3<2
    end=endpoints(C);rows=[]
    for x,p in possible_powers(99):
        if cap*ratio(x)**3<2:break
        if ((1+x)*(1+5**e5))%9==0:continue
        for h,used in root_paths(p):
            T=2/(sm*ratio(x)*h)
            if T<=1:continue
            vals,info=options(end,used,C)
            start=below3(T,vals,{v:a for v,(a,_) in info.items()})[0]
            hi=upper3(T,vals,info,C,start)[0]
            # For y<=z<=w the relative excess of three gains is <= 7/y.
            Y=int(7/(T/(hi*B)-1)) if hi*B<T else None
            rows.append((x,p,h,used,T,Y))
            print('first',x,sorted(used),'second bound',Y,'gap',float(1-hi/T),flush=True)
    return rows
if __name__=='__main__':
    import sys
    first(int(sys.argv[1]))
