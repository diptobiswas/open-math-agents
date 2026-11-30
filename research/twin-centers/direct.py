from math import isqrt
from pathlib import Path

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

bound=20000
members=[p for p in range(2,2*bound+1) if prime(p) and (prime(p+2) or prime(p-2))]
counts=[0]*(bound+1)
for i,p in enumerate(members):
    for j in range(i,len(members)):
        q=members[j]
        if p+q>2*bound: break
        if not (p+q)%2:counts[(p+q)//2]+=1
centers={u for u in range(1,bound//3+2) if prime(6*u-1) and prime(6*u+1)}
last=[0,0,0]
for m in range(1,bound//3):
    strict=sum(1 for u in centers if 2*u<m and m-u in centers)
    diag=int(m%2==0 and m//2 in centers)
    expected=(strict+diag+int(m-1 in centers),2*strict+diag+int(m==1),strict+diag+int(m in centers))
    assert expected==tuple(counts[3*m-1:3*m+2])
    if strict<3:last[strict]=m
print('Plateaus:',[(n,counts[n]) for n in range(2,bound) if counts[n-1]==counts[n]==counts[n+1]])
print('Last m with exactly 0,1,2 distinct pairs below',bound//3,':',last)
