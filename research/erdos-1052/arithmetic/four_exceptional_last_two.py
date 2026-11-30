"""Enumerate bounded second and third powers and close the last path exactly."""
from fractions import Fraction as F
from math import prod
from semiprime_path_pairs import endpoints,tail
from semiprime_localized_prefixes import options
from four_exceptional_pairs import upper2
from four_exceptional_forced_starts import upper_one
from four_exceptional_first_paths import first,C
from three_exceptional_frontier import ratio,possible_powers,root_paths
from three_exceptional_exact import terminal_search
from functools import lru_cache
from flint import fmpz

def incompatible(e5,pairs):
    # Include the shifted exact powers of every fixed path vertex.
    powers={3:3,5:5**e5}
    for x,p,used in pairs:
        powers[p]=x
        q=p
        from semiprime_path_pairs import predecessor
        for _ in range(len(used)-1):
            u=2*q-1
            q=predecessor(q)[0]
            assert q in used
            powers[q]=u
    shifts=prod(x+1 for x in powers.values())
    return any(shifts%(p*x)==0 for p,x in powers.items())

def scan(e5):
    B=ratio(65536)
    vals,info=options(endpoints(C),set(),C);common=tail(C,1)
    missing=[];counts=[0]*4;largest=0;max_exact=0
    pp=lru_cache(maxsize=10)(possible_powers)
    exact=pp(501000)
    for x,p,h,A,T,Y in first(e5):
        if Y is None or Y>400000:
            missing.append(('second',x,A,T,Y));continue
        for y,b in pp(Y):
            if y<=x or b in A:continue
            for k,V in root_paths(b):
                if A&V:continue
                fixed=[(x,p,A),(y,b,V)]
                if incompatible(e5,fixed):continue
                used=A|V;goal=T/(ratio(y)*k)
                if goal<=1:continue
                counts[0]+=1
                hi=upper2(goal,vals,info,used,common)[0]
                Z=int(3/(goal/(hi*B)-1)) if hi*B<goal else None
                if Z is None or Z>400000:
                    missing.append(('third',x,y,used,goal,Z));continue
                largest=max(largest,Z)
                for z,q in pp(Z):
                    if z<=y or q in used:continue
                    for m,W in root_paths(q):
                        if W&used or incompatible(e5,fixed+[(z,q,W)]):continue
                        target=goal/(ratio(z)*m)
                        if target<=1:continue
                        counts[1]+=1;allused=used|W
                        best=upper_one(target,vals,info,allused,common)
                        if best*B*ratio(max(z,1000))<target:continue
                        counts[2]+=1
                        M,n,found=terminal_search(target,allused,max(1000,z),exact)
                        counts[3]+=n;max_exact=max(max_exact,M)
                        if found:missing.append(('candidate',x,y,z,allused,target,found))
        print('through first',x,sorted(A),'counts',counts,'missing',len(missing),flush=True)
    print('5 exponent',e5,'checked',counts,'largest third bound',largest,'largest terminal cutoff',max_exact,'unresolved',len(missing),flush=True)
    for row in missing[:35]:print(row,flush=True)
    return missing
if __name__=='__main__':
    import sys
    rows=scan(int(sys.argv[1]))
    if rows:sys.exit(1)
