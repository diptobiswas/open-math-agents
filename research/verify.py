"""Independent CRT/totient implementation for the order sieve (Python standard library)."""
from functools import cache
from math import gcd
import random

@cache
def phi(n):
    v, remaining, p = n, n, 2
    while p*p <= remaining:
        if remaining % p == 0:
            v -= v//p
            while remaining % p == 0:
                remaining //= p
        p += 1 if p == 2 else 2
    return v if remaining == 1 else v-v//remaining

@cache
def stable(n):
    if n == 1: return 0
    even_part = n & -n
    odd_part = n//even_part
    if odd_part == 1: return 0
    residue = pow(2,stable(phi(odd_part)),odd_part)
    return even_part*(residue*pow(even_part,-1,odd_part)%odd_part)

def direct(d,b):
    return gcd((1<<d)-1,(1<<stable(d))+b)

def basis(d):
    a,b=(d,0),(-stable(d),1)
    dot=lambda a,b: a[0]*b[0]+a[1]*b[1]
    while True:
        if dot(b,b)<dot(a,a): a,b=b,a
        n,k=dot(a,a),dot(a,b)
        if 2*abs(k)<=n: return a,b
        q=(abs(k)+n//2)//n
        if k<0:q=-q
        b=(b[0]-q*a[0],b[1]-q*a[1])

def sieve(d,b):
    a,c=basis(d)
    assert abs(a[0]*c[1]-a[1]*c[0])==d
    def rel(p):
        x,y=p
        return (1<<max(x,0))*(-b)**max(y,0)-(1<<max(-x,0))*(-b)**max(-y,0)
    return gcd(rel(a),rel(c))

if __name__=='__main__':
    rng=random.Random(479419)
    orders=list(range(1,1001))+rng.sample(range(1001,100001),30)
    for b in [3,5,7]:
        for d in orders:
            assert sieve(d,b)==direct(d,b)
    print('Direct gcd and lattice gcd agree on 1,030 orders for each of three shifts.')
    for d in [1_234_567,2_345_679,4_444_444,7_777_777,10_000_000]:
        if sieve(d,3)!=1: raise ValueError(d)
    print('Five larger orders independently checked.')
