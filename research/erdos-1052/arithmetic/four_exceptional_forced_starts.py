"""Resolve the two remaining two-large-exception cases by forced prime divisors."""
import json
from fractions import Fraction as F
from semiprime_path_pairs import endpoints,tail
from semiprime_localized_prefixes import options,ceiling
from semiprime_last_path import oddpart
from semiprime_support_census import prime
from three_exceptional_frontier import ratio
from four_exceptional_pairs import C,OMITTED
from bisect import bisect_left


def known_start(p,blocked,eps):
    # Every possible gain is in a bucket [g,g*(1+eps)]. When the
    # remaining core is large this covers every larger exponent at once.
    result=set()
    def visit(p,g,used):
        result.add((g,used))
        e=1
        while True:
            q=(1+p**e)//2;c=oddpart(q-1)
            if F(4*c,4*c-3)<=1+eps:return
            if q>5 and q not in used and q not in blocked and prime(q):
                visit(q,g*F(2*q,2*q-1),used|{q})
            e*=2
    visit(p,F(1),frozenset({p}))
    return result


def upper_one(T,vals,info,blocked,common):
    best=F(1)
    for k in range(bisect_left(vals,T)-1,-1,-1):
        g=vals[k]
        if g*common<=best:break
        used,q=info[g]
        if used&blocked:continue
        best=max(best,g*(ceiling(q,C) if q else common))
    return best


def verify():
    from three_exceptional_last_paths import certify
    with open('four-exceptional-pairs.json') as f:rows=json.load(f)
    assert len(rows)==2
    vals,info=options(endpoints(C),set(),C)
    eps=F(1,10**17)
    for row in rows:
        e5,x,p,y,b,u,v,blocked,target,_=row
        assert (e5,x,p)==(1,7,7)
        if y==97:
            assert b==97 and (1+97)%(7*7)==0
            print('97 supplies 7 squared against exact 7');continue
        assert y==b==67 and 68%17==0
        # 17 is forced; 2*17-1=33 cannot be a power of an odd prime.
        from semiprime_support_census import prime_power
        assert prime_power(2*17-1) is None and 17 not in blocked
        T=F(target);blocked=set(blocked)
        states=known_start(17,blocked,eps)
        further=[]
        for g,used in states:
            if g>=T:continue
            cap=upper_one(T/g,vals,info,blocked|used,tail(C,1))
            if g*(1+eps)*OMITTED*cap>=T:
                further.append((g,used))
        print('67 forces a path starting at 17; buckets',len(states),'additional exact checks',len(further),flush=True)
        for g,used in further:
            bound=T/g
            result=certify(bound,blocked|used,low=bound/((1+eps)*OMITTED))
            print('17 path prefix',g,'other search',result,flush=True)
        assert not further,further
    print('at most one exceptional exact power exceeds 10^15 when a>=60 and k<=4')
if __name__=='__main__':
    verify()
