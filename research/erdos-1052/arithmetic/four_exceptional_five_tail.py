"""Exclude absent or high powers of 5 in the four-exception case."""
from itertools import product
from math import prod
from semiprime_core_envelope import bounds
from semiprime_path_pairs import endpoints,tail
from semiprime_localized_prefixes import options
from three_exceptional_frontier import ratio,possible_powers,root_paths
from four_exceptional_forced_starts import upper_one
from fractions import Fraction as F

def scan(min_e=5):
    G=bounds(4,6,12)[0];B=ratio(65536);Z=1000
    U=B*ratio(Z);small=F(4,3);five=ratio(5**min_e)
    product_bound=G*U*small*five
    assert product_bound*ratio(11)*ratio(17)*ratio(19)<2
    assert product_bound*ratio(7)*ratio(31)**2<2
    limit=4000
    assert product_bound*ratio(7)*ratio(11)*ratio(limit)<2
    powers=possible_powers(limit)
    C=2_000_000
    vals,info=options(endpoints(C),set(),C);common=tail(C,1)
    count=0;unresolved=[]
    for y,b in powers:
        if not 7<y<31:continue
        for z,p in powers:
            if z<=y or p in (7,b):continue
            if product_bound*ratio(7)*ratio(y)*ratio(z)<2:break
            shifts=4*8*(y+1)*(z+1)
            if any(shifts%(x*q)==0 for x,q in ((3,3),(7,7),(y,b),(z,p))):continue
            for (g,X),(h,Y),(i,W) in product(root_paths(7),root_paths(b),root_paths(p)):
                if X&Y or X&W or Y&W:continue
                used=X|Y|W;T=2/(small*ratio(7)*ratio(y)*ratio(z)*g*h*i)
                if T<=1:continue
                count+=1
                Ufinal=B*ratio(max(Z,z))
                best=upper_one(T,vals,info,used,common)
                if best*Ufinal*five>=T:
                    unresolved.append((y,z,sorted(used),T,best))
    print('5 absent or exponent at least',min_e,'fixed configurations',count,'unresolved',len(unresolved),flush=True)
    for row in unresolved[:12]:print(row[:3],float(row[3]),float(row[4]),flush=True)
    return unresolved

if __name__=='__main__':
    import sys
    rows=scan(int(sys.argv[1]) if len(sys.argv)>1 else 5)
    assert not rows,rows
