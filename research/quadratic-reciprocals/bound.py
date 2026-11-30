"""An exact interval for the infinite sum, with denominator 10^30 in the logs."""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
scale=10**30
N, pair_count, low, high = map(int,Path('prefix.log').read_text().splitlines()[-1].split())
start,T,possible,finite = map(int,Path('tail-verified.log').read_text().split())
assert start==N and pair_count>1 and high-low==2*pair_count
# For r modulo d and x>=T, the sum of 1/x^2 in that class lies within
# 1/T^2 of 1/(d*T), by comparison with the integral of the decreasing function.
primes=[13,17,29,37,41,53,61,73,89,97,101,109]
density=F(1,10);error=1
best=F(2,T)
for p in primes:
    blocked={j for j in range(p) if ((10*j+4)**2+1)*((10*j+6)**2+1)%p==0}
    assert len(blocked)==4 and all(p%k for k in range(2,isqrt(p)+1))
    density*=F(p-4,p);error*=5
    tail=2*density/T+F(2*error,T*T)
    if tail<best:best,used=tail,p
lo=F(low,scale);hi=F(high+finite,scale)+best
print('N',N,'T',T,'last wheel prime',used,'exact lower',lo,'exact upper',hi)
def fmt(x,up=False):
    a=(x*10**21).__ceil__() if up else (x*10**21).__floor__()
    return f'{a//10**21}.{a%10**21:021d}'
print('Outward decimal bounds',fmt(lo),fmt(hi,True))
n=0
while (int(lo*10**(n+1))==int(hi*10**(n+1))):n+=1
print('Verified digits',n,int(lo*10**n))
assert int(lo*10**11)==int(hi*10**11)==35774514714
