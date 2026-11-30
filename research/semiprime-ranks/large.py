"""Verify the interval [10^12,10^17] using Dusart's published prime bounds and exact rational arithmetic."""
from fractions import Fraction
from math import isqrt
from bisect import bisect_left
from itertools import accumulate
from functools import lru_cache

SCALE=10**9
def log_interval(a):
    # log(a/256) = 2 sum z^(2j+1)/(2j+1), 0 <= z <= 1/3.
    z=Fraction(a-256,a+256)
    partial=2*sum(z**(2*j+1)/(2*j+1) for j in range(13))
    upper=partial+2*z**27/(27*(1-z*z))
    return int(partial*SCALE),-((-upper*SCALE)//1)
table=[log_interval(a) for a in range(256,513)]
ll2,ul2=table[-1]

LIMIT=100000
pr=bytearray(b'\1')*(LIMIT+1);pr[:2]=b'\0\0'
for p in range(2,isqrt(LIMIT)+1):
    if pr[p]:pr[p*p::p]=b'\0'*((LIMIT-p*p)//p+1)
small=list(accumulate(pr))
def pi_bounds(y):
    if y<=LIMIT:return small[y],small[y]
    k=y.bit_length()-1
    i=(256*y>>k)-256
    lo=k*ll2+table[i][0];hi=k*ul2+table[i+1][1]
    # Dusart 2010 Theorem 6.9, valid together beyond 60184.
    return y*SCALE//(hi-SCALE),-(-y*SCALE//(lo-11*SCALE//10))

nodes=[2]
while nodes[-1]<isqrt(10**17):
    t=nodes[-1];nodes.append(t+max(1,t//100))
prefix=[pi_bounds(n) for n in nodes]
def bounds(x):
    s=isqrt(x);size=bisect_left(nodes,s)
    A=B=0; old=1;prevLo=prevHi=0;pl=pu=0
    for j in range(size+1):
        stop=nodes[j] if j<size else s
        # The last bucket may have just one integer.
        lo=pi_bounds(x//stop)[0];hi=pi_bounds(x//(old+1))[1]
        # Discrete summation by parts, selecting the safe direction for signed differences.
        dl,du=prevLo-lo,prevHi-hi
        A+=dl*(pl if dl>=0 else pu);B+=du*(pu if du>=0 else pl)
        pl,pu=prefix[j] if j<size else pi_bounds(s)
        prevLo,prevHi,old=lo,hi,stop
    A+=prevLo*pl-pu*(pu-1)//2
    B+=prevHi*pu-pl*(pl-1)//2
    return A,B

if __name__=='__main__':
    x=10**12;lo,hi=bounds(x);n=0
    min_upper=None;min_lower=None
    while x<10**17:
        y=min(10**17,x+x//100)
        lo_y,hi_y=bounds(y)
        # Monotonicity of the exact rank covers the full integer interval [x,y].
        assert 7*hi_y<x and y<11*lo,(x,y,lo,hi_y)
        a=Fraction(x,7*hi_y);b=Fraction(11*lo,y)
        min_upper=min(a,min_upper) if min_upper else a
        min_lower=min(b,min_lower) if min_lower else b
        n+=1;x,lo,hi=y,lo_y,hi_y
    print('covered 1000000000000 to',x,'using',n,'overlapping closed intervals')
    print('minimum endpoint ratios x/(7U(y)) and 11L(x)/y:',min_upper,min_lower)
    print('final lower/upper bounds for semiprime count:',lo,hi)
