"""Exact terminal and binary closure in the remaining single-path search."""
from bisect import bisect_left
from fractions import Fraction as F
from semiprime_last_path import oddpart, tail, exit_bound
from semiprime_path_pairs import endpoints
from semiprime_support_census import prime, prime_power
from three_exceptional_frontier import scan,ratio,root_paths,possible_powers

MIN_BINARY=16
MIN_LARGEST=1000
SECOND=500_000


def largest_binary(z,min_a=MIN_BINARY):
    # Remaining gain is strictly positive at any unfinished path.
    a=min_a
    while ratio(1<<a)>=z:a+=1
    return ratio(1<<a)


def close(z,b,small,min_a=MIN_BINARY):
    if z<=1:return []
    # If (1+1/u)(1+1/v)=z, then min(u,v) <= 3/(z-1)
    # since 1/u+1/v+1/(uv) <= 3/min(u,v).
    bound=int(3/(z-1))
    hits=set()
    power=1<<min_a
    while power<=bound:
        lhs=z/ratio(power)
        if lhs>1:
            pp=1/(lhs-1)
            if pp.denominator==1 and pp>small and prime_power(int(pp)) is not None and prime_power(int(pp))[0]==b:
                x=int(pp)
                if not prime((x+1)//2):
                    hits.add((power,x))
        power*=2
    x=b
    while x<=bound:
        if x>small and not prime((x+1)//2):
            lhs=z/ratio(x)
            if lhs>1:
                v=1/(lhs-1)
                if v.denominator==1 and v>=1<<min_a and int(v)&(int(v)-1)==0:
                    hits.add((int(v),x))
        x*=b
    return hits


def terminal_search(T,blocked,small,powers,*,fixed_binary=None,min_a=MIN_BINARY):
    def biggest(z):
        return fixed_binary if fixed_binary is not None else largest_binary(z,min_a)
    def finish(z,p,H):
        if fixed_binary is None:
            return close(z,p,H,min_a)
        r=z/fixed_binary
        if r<=1:return ()
        x=1/(r-1)
        if x.denominator!=1 or x<=H:return ()
        n=int(x);pp=prime_power(n)
        if not pp or pp[0]!=p or prime((n+1)//2):return ()
        return [(fixed_binary,n)]
    bmax=biggest(T)
    if bmax>=T:return 0,0,[]
    gap=T/bmax-1
    H=max(small,int(2/gap)+1)
    hits=[]
    for x,b in powers[:bisect_left(powers,(H+1,0))] if H>small else ():
        if x<=small or b in blocked:continue
        for g,vertices in root_paths(b):
            if blocked&vertices:continue
            t=T/(ratio(x)*g)
            if t>1:
                power=1/(t-1)
                if (fixed_binary is None or t==fixed_binary) and power.denominator==1 and power>=1<<min_a and int(power)&(int(power)-1)==0:
                    hits.append((b,int(power),x,vertices))
    assert H<=powers[-1][0] or H==small
    # Now x>H, so the path must have positive gain and contain a small recipient.
    low=T/(bmax*ratio(H))
    assert low>1
    M=16
    while exit_bound(M)>=low:M*=2
    seen=set()
    def visit(p,g,used):
        if g>=T or (fixed_binary is not None and fixed_binary*g>=T):return
        state=(p,g,used)
        if state in seen:return
        seen.add(state)
        for power,x in finish(T/g,p,H):
            hits.append((p,power,x,used))
        maxB=biggest(T/g)
        e=1
        while True:
            x=p**e;q=(x+1)//2;c=oddpart(q-1)
            if g*maxB*tail(c)*ratio(max(H,2*c+1)) < T:break
            if q not in used and q not in blocked and q>5 and prime(q):
                visit(q,g*ratio(x),used|{q})
            e*=2
    from semiprime_last_path import prefixes
    for q in endpoints(M):
        if q in blocked:continue
        for g,used,_ in prefixes(q,blocked):
            visit(q,g,used)
    return M,len(seen),hits


if __name__=='__main__':
    rows=scan(ratio(1<<MIN_BINARY),SECOND,MIN_LARGEST,ordered=True)
    print('single-path searches',len(rows),flush=True)
    powers=possible_powers(SECOND+1000)
    total=0;maxcut=0;hits=[]
    for i,row in enumerate(rows):
        e5,x,p,y,b,u,v,blocked,T,_=row
        cutoff,nodes,found=terminal_search(T,frozenset(blocked),max(MIN_LARGEST,y),powers)
        total+=nodes;maxcut=max(maxcut,cutoff)
        if found:
            hits.append((row,found))
            print('mathematical candidate',row,found,flush=True)
        if (i+1)%100==0:print('processed',i+1,'states',total,'largest cutoff',maxcut,flush=True)
    print('certified configurations',len(rows),'states',total,'largest cutoff',maxcut,'candidate count',len(hits),flush=True)
    assert not hits
