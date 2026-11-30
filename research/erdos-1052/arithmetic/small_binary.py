"""Exhaust all odd components at binary exponents one through fifteen."""
from functools import cache
from math import gcd, prod
from flint import fmpz
from semiprime_support_census import prime_power as power_component

@cache
def fact(n):
    return tuple((int(p),int(e)) for p,e in fmpz(n).factor())

def v2(n):
    return (n & -n).bit_length()-1

def first_power(p,e,t):
    q=p**e
    while q<t:
        q*=p
        e+=1
    return q,e

def tree(a,limit=50000,maxwidth=5000):
    rows=[]
    def go(N,D,t,used,prefix):
        if len(rows)>=limit:raise ValueError('state limit')
        row={'N':N,'D':D,'t':t,'used':used};rows.append(row)
        if N==D:row['found']=(1<<a)*prod(prefix);return
        if N<D:row['over']=True;return
        if gcd(used,D)>1:row['gcd']=True;return
        M=fact(D);b=v2(N)
        if len(M)>b:row['slots']=True;return
        # Each mandatory power is divisible by its full prime power in D.
        # The other components each weigh at most 1+1/h.
        def cap(h):
            powers=[first_power(p,e,h)[0] for p,e in M]
            spare=b-len(M)
            return D*prod(q+1 for q in powers)*(h+1)**spare>=N*prod(powers)*h**spare
        h=t
        while cap(h):h*=2
        lo=t-1
        while lo+1<h:
            mid=(lo+h)//2
            if cap(mid):lo=mid
            else:h=mid
        row['h']=h;row['powers']=[first_power(p,e,h)[0] for p,e in M]
        smooth=(b==len(M)+1 and h-t>min(maxwidth,80))
        pull=not smooth and b>len(M) and h-t>maxwidth and len(M)>0 and b-len(M)<=3
        if pull:
            row['pull']=True
        if smooth:
            row['smooth']=True
        if b==len(M) or pull or smooth:
            bound=(b*N)**(2**(b-len(M)))+1 if pull else h
            possible=set()
            for p,e in M:
                q,_=first_power(p,e,t)
                while q<bound:
                    possible.add(q);q*=p
            if smooth:
                values=[1]
                primes=sorted(set(dict(M))|set(dict(fact(N))))
                for p in primes:
                    prior=values.copy();power=p
                    while power<=h:
                        values.extend(v*power for v in prior if v*power<=h);power*=p
                possible.update(v-1 for v in values if t<=v-1<h)
        else:
            if h-t>maxwidth:raise ValueError(('width',t,h,prefix,b,len(M)))
            possible=range(t,h)
        children=[]
        for q in sorted(possible):
            if q%2==0 or gcd(q,used)>1:continue
            pc=power_component(q)
            if not pc:continue
            p,e=pc
            if D%p==0 and e<dict(M)[p]:continue
            if v2(q+1)>b:continue
            # Child with contaminated denominator is immediately impossible.
            num=N*q;den=D*(q+1);g=gcd(num,den)
            if gcd(used*q,den//g)>1:continue
            children.append(q);go(num//g,den//g,t if pull else q+1,used*q,prefix+[q])
        row['children']=children
    go(2**(a+1),2**a+1,3,2,[])
    return rows

if __name__ == "__main__":
    found=set()
    for a in range(1,16):
        rows=tree(a,maxwidth=1000000)
        answers={r["found"] for r in rows if "found" in r}
        print(a,len(rows),sorted(answers),flush=True)
        found.update(answers)
    assert found=={6,60,90,87360}
