from pathlib import Path
from collections import defaultdict
from math import isqrt
from functools import cache
# Independent straightforward trial division on every fallback endpoint.
@cache
def prime(n):
    if n<2 or n%2==0:return n==2
    return all(n%d for d in range(3,isqrt(n)+1,2))
groups=defaultdict(set)
for row in Path('witnesses.log').read_text().splitlines():
    _,_,m,u,v=row.split()
    m,u,v=map(int,(m,u,v))
    assert 0<u<v and u+v==m
    assert all(prime(6*i+j) for i in (u,v) for j in (-1,1))
    groups[m].add(u)
assert len(groups)==648 and all(len(us)==2 for us in groups.values())
print('Independently verified',sum(map(len,groups.values())),'distinct witness pairs across',len(groups),'fallback sums.')
