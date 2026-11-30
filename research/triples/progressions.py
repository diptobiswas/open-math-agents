from math import gcd,lcm
from itertools import permutations
from functools import cache
from collections import defaultdict
import sys,json

@cache
def factors(n):
    out=[];p=2
    while p*p<=n:
        e=0
        while n%p==0:n//=p;e+=1
        if e:out.append((p,e))
        p+=1 if p==2 else 2
    if n>1:out.append((n,1))
    return out

def divisors(fs):
    ds=[1]
    for p,e in fs:ds=[v*p**k for v in ds for k in range(e+1)]
    return sorted(ds)

def crt(x,m,y,n):
    d=gcd(m,n)
    if (y-x)%d:return None
    k=(y-x)//d*pow(m//d,-1,n//d)%(n//d)
    return (x+k*m)%(m*(n//d)),m*(n//d)

def scan(Lmax,Mmax):
    out=defaultdict(dict)
    for L in range(1,Lmax+1):
        ds=divisors([(p,3*e) for p,e in factors(L)])
        xs=[d for d in ds if d<=Mmax]; prod=L**3
        for i,a in enumerate(xs):
            if a>L:break
            for b in xs[i:]:
                if b*b*a>prod:break
                if prod%(a*b):continue
                c=prod//(a*b)
                m=a+b+c
                if m>Mmax or gcd(a,gcd(b,c))>1:continue
                for w in set(permutations((a,b,c))):
                    v=(0,1)
                    for j,x in enumerate(w):
                        v=crt(*v,-j,L//gcd(x,L))
                        if v is None:break
                    if v is None:continue
                    r0,period=v
                    assert period==L
                    if r0==0:r0=L
                    n0=sum(x*(r0+j) for j,x in enumerate(w))//L
                    if (n0%m) not in out[m] or out[m][n0%m][-1]>n0:
                        out[m][n0%m]=[*w,L,r0,n0]
    return out
if __name__=='__main__':
    out=scan(*map(int,sys.argv[1:3]))
    json.dump(out,open('families.json','w'))
    print('moduli',len(out),'families',sum(map(len,out.values())))
    for k in sorted(out)[:80]:
        print(k,len(out[k]),sorted(out[k]) if len(out[k])<15 else '')
