"""Resolve the last two rational intervals from the three-exception calculation."""
import json
from fractions import Fraction as F
from semiprime_last_path import exit_bound, oddpart, prefixes, tail
from semiprime_path_pairs import endpoints
from semiprime_support_census import prime
from three_exceptional_frontier import A,E


def certify(T,blocked,*,low=None):
    if low is None: low=T/(A*E)
    cutoff=32
    while exit_bound(cutoff)>=low:cutoff*=2
    stack=[]
    used_states=set()
    depth=0
    largest=0
    for q in endpoints(cutoff):
        if q in blocked:continue
        for g,used,rows in prefixes(q,blocked):
            if g<T:stack.append((q,g,used,len(rows)))
    while stack:
        p,g,used,d=stack.pop()
        if g>=low:
            raise ArithmeticError(('unresolved gain',T,p,g,used))
        key=(p,g,used)
        if key in used_states:continue
        used_states.add(key)
        depth=max(depth,d);largest=max(largest,p)
        e=1
        while True:
            x=p**e;q=(x+1)//2;c=oddpart(q-1)
            if g*tail(c)<low:break
            if q>5 and q not in used and q not in blocked and prime(q):
                nxt=g*F(x+1,x)
                if nxt<T:stack.append((q,nxt,used|{q},d+1))
            e*=2
    return cutoff,len(used_states),depth,largest


if __name__=='__main__':
    with open('three-exceptional-frontier.json') as f:rows=json.load(f)
    assert len(rows)==2
    for row in rows:
        T=F(row[-2]);blocked=set(row[-3])
        print('target',T,'blocked',sorted(blocked),'cutoff states depth largest',certify(T,blocked),flush=True)
