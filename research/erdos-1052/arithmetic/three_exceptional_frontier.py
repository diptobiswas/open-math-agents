"""Exact gain exclusions when three exceptional bases include a very large component."""
from bisect import bisect_left
from fractions import Fraction as F
from math import prod
from semiprime_core_envelope import bounds
from semiprime_path_pairs import endpoints, prices, below, predecessor, tail

CUTOFF=2_000_000
SECOND=200_000
LARGE=10**12
BINARY=2**60
A=1+F(1,BINARY)
E=1+F(1,LARGE)
def ratio(x):return 1+F(1,x)


def root_paths(b):
    used={b};g=F(1)
    yield g,frozenset(used)
    while (pp:=predecessor(b)) and pp[0]>5 and pp[0] not in used:
        p=pp[0];g*=F(2*b,2*b-1);used.add(p)
        yield g,frozenset(used)
        b=p


def endpoints_table(end):
    return prices(end,set())


def possible_powers(limit):
    out=[]
    from semiprime_support_census import prime
    for p in endpoints(limit):
        x=p
        while x<=limit:
            if not prime((x+1)//2):
                out.append((x,p))
            x*=p
    return sorted(out)


def two_large(end,cap,binary=A,second=SECOND):
    # Two large exceptional exact components leave one other root.
    # A repeated or absent 3 or 5 cannot supply enough total gain.
    two=ratio(second)**2
    for low in [F(10,9)*F(6,5),F(4,3)*F(26,25)]:
        assert binary*two*cap*ratio(7)*low<2
    assert binary*two*cap*F(8,5)*ratio(22)<2
    options=[(x,p) for x,p in possible_powers(21) if (x+1)%3]
    assert options==[(7,7),(19,19)]
    for b,_ in options:
        for g,used in root_paths(b):
            T=F(5,4)/(ratio(b)*g)
            vals,sets=prices(end,used)
            best,_=below(T,vals,sets)
            assert best*tail(CUTOFF,2)*binary*two<T,(b,g,T,best)
    return True


def scan(binary=A,second=SECOND,largest=LARGE,*,ordered=False):
    end=endpoints(CUTOFF)
    cap,_=bounds(3,6,12)
    assert two_large(end,cap,binary,second)
    large=ratio(largest)
    # With one large component, two distinct other powers are at least 7 and 11.
    assert binary*large*cap*F(10,9)*F(6,5)*ratio(7)*ratio(11)<2
    assert binary*large*cap*F(4,3)*ratio(5**4)*ratio(7)*ratio(11)<2
    # The case 5^3 has 9 | 1+5^3, contradicting exact 3.
    assert (1+5**3)%9==0
    assert binary*large*cap*F(8,5)*ratio(45)**2<2
    powers=possible_powers(second)
    vals,sets=endpoints_table(end)
    suffix=tail(CUTOFF,1)*binary
    unresolved=[]
    counted=0
    min_target=None
    for e5 in (1,2):
        fixed3=F(4,3)*ratio(5**e5)
        for x,p in powers:
            if x>=45:break
            for y,b in powers:
                if y<=x or b==p:continue
                last=ratio(max(largest,y)) if ordered else large
                if binary*last*cap*fixed3*ratio(x)*ratio(y)<2:break
                if ((1+5**e5)*(1+x)*(1+y))%9==0:continue
                fixed=fixed3*ratio(x)*ratio(y)
                for u,us in root_paths(p):
                    for v,vs in root_paths(b):
                        if us&vs:continue
                        T=2/(fixed*u*v)
                        if T<=1:continue
                        counted+=1
                        if min_target is None or T<min_target:min_target=T
                        blocked=us|vs
                        idx=bisect_left(vals,T)-1
                        while sets[vals[idx]]&blocked:idx-=1
                        best=vals[idx]
                        if best*suffix*last>=T:
                            unresolved.append((e5,x,p,y,b,u,v,tuple(sorted(blocked)),T,best))
    print('fixed configurations',counted,'minimum target',min_target,float(min_target),
          'unresolved',len(unresolved),flush=True)
    return unresolved

if __name__=='__main__':
    import json
    rows=scan()
    with open('three-exceptional-frontier.json','w') as f:
        json.dump([[str(x) if isinstance(x,F) else x for x in row] for row in rows],f)
    for row in rows[:8]:print(row)
