"""The 5^4 case with four exceptional roots and one unrestricted terminal."""
from fractions import Fraction as F
from itertools import product
from math import prod
from semiprime_core_envelope import bounds
from semiprime_path_pairs import endpoints,tail
from semiprime_localized_prefixes import options
from three_exceptional_frontier import ratio,possible_powers,root_paths
from four_exceptional_pairs import upper2
from four_exceptional_forced_starts import upper_one

def verify():
    sm=F(4,3)*ratio(625);B=ratio(65536);large=ratio(1000)
    G=bounds(4,6,12)[0];cap=sm*B*large*G
    assert cap*ratio(11)*ratio(17)*ratio(19)<2
    assert cap*ratio(7)*ratio(31)**2<2
    C=2_000_000;vals,info=options(endpoints(C),set(),C);common=tail(C,1)
    known=0;largest=0;count=0
    for y,b in possible_powers(30):
        if y<=7:continue
        for (g,A),(h,V) in product(root_paths(7),root_paths(b)):
            if A&V:continue
            T=2/(sm*ratio(7)*ratio(y)*g*h);used=A|V
            if T<=1:continue
            upper=upper2(T,vals,info,used,common)[0]
            assert upper*B<T
            # z<=w implies (1+1/z)(1+1/w)-1 <= 3/z.
            Z=int(3/(T/(upper*B)-1));known+=1;largest=max(largest,Z)
            for z,p in possible_powers(Z):
                if z<=y or p in used:continue
                shifts=4*626*8*(1+y)*(1+z)
                if any(shifts%(x*q)==0 for x,q in ((3,3),(625,5),(7,7),(y,b),(z,p))):continue
                for k,W in root_paths(p):
                    if W&used:continue
                    target=T/(ratio(z)*k)
                    if target<=1:continue
                    count+=1
                    best=upper_one(target,vals,info,used|W,common)
                    assert best*B*large<target,(y,z,used|W,target)
    print('first two paths',known,'largest third-power bound',largest,'final path configurations',count,'unresolved',0)
if __name__=='__main__':
    verify()
