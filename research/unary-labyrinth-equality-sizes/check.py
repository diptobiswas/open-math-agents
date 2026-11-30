"""Exact finite bounds for OEIS A157656. Python 3.9+, standard library."""
from itertools import combinations
from math import gcd, lcm, prod
from functools import cache

SIZES = (*range(1,20),22,23)

@cache
def periods(budget):
    """LCMs of multisets of positive integers of total cost at most budget."""
    return frozenset({1}.union(*(set(lcm(d,q) for q in periods(budget-d))
                                for d in range(1,budget+1))))

def divisors(p):
    return (d for d in range(1,p+1) if p%d==0)

def exceptional(n):
    N=n-1
    if N==0:
        return set()
    bad=set()
    for z in range(N+1):
        for h in range(1,N-z+1):
            for b in range(1,h+1):
                d=h//b*b
                transient=min((N-1)**2+1,z+d*(N-b))
                for q in periods(N-z-h):
                    P=lcm(b,q)
                    if 1+transient+P <= N*N+2:
                        continue
                    bad.update(p for p in divisors(P) if 1+transient+p>N*N+2)
    return bad

def lower(n):
    """The directed cycle with the edge from its last room to its second."""
    if n==1:
        return 2
    full=(1<<n)-1
    state=1
    seen=set()
    while state not in seen:
        seen.add(state)
        state=((state<<1)&full) | (3 if state>>(n-1) else 0)
    return len(seen)

def independent(n):
    """Second certificate: enumerate SCC profiles directly, without the LCM DP."""
    N=n-1
    options=[(h,b) for h in range(1,N+1) for b in range(1,h+1)]
    bad=set()
    def visit(rem,first,P,slow):
        if slow:
            U=min((N-1)**2+1,rem+slow)
            if 1+U+P>N*N+2:
                bad.update(t for t in divisors(P) if 1+U+t>N*N+2)
        for j in range(first,len(options)):
            h,b=options[j]
            if h>rem:break
            visit(rem-h,j,lcm(P,b),max(slow,(h//b*b)*(N-b)))
    visit(N,0,1,0)
    return bad

def run():
    for n in SIZES:
        bad=exceptional(n)
        assert bad==({420} if n in (22,23) else set()), (n,bad)
        assert lower(n)==(n-1)**2+2
    for n in (20,21,*range(24,37)):
        cycles=(3,4,5,7) if n<=21 else ((3,5,7,8) if n<=29 else (2,3,5,7,11))
        assert sum(cycles)+1<=n and prod(cycles)==lcm(*cycles)>(n-1)**2+2
    qs=(3,4,5,7)
    assert all(lcm(a,b)-(a+b)>3 for a,b in combinations(qs,2))
    for N in [21,22]:
        e=N-sum(qs)
        # On a branch containing at most one of the selected components.
        T=e+e*(max(qs)+e)
        assert 1+420+T<=N*N+2
    assert 1+420+max(4*(10-4),6*(10-6))<=22**2+2
    print('Lower witnesses and all finite period tests passed.')
    print('The only exceptional minimum period is 420, at n=22 and n=23.')
    if __name__=='__main__' and '--independent' in __import__('sys').argv:
        for n in SIZES:
            assert independent(n)==exceptional(n),n
        print('The independent enumeration of component profiles agrees for every size.')
if __name__=='__main__':
    run()
