from large import bounds
from fractions import Fraction
from math import isqrt
start=10**7;end=10**12
x=start;lo,hi=bounds(x)
ranges=[]
while x<end:
    y=min(end,x+x//100); yl,yu=bounds(y)
    # S is nondecreasing. A semiprime multiple of its rank with both factors >1 has prime quotient.
    # Every possible quotient is between these two integer bounds inclusive.
    assert lo>1 and yu<x
    left=(x+yu-1)//yu;right=y//lo
    ps=[p for p in range(left,right+1) if p>=2 and all(p%d for d in range(2,isqrt(p)+1))]
    if ps:
        assert ps==[7],(x,y,ps)
        if ranges and ranges[-1][1]==x:ranges[-1][1]=y
        else:ranges.append([x,y])
    x,lo,hi=y,yl,yu
print('Only remaining intervals from 10^7 to 10^12 (each requires quotient 7):',ranges)
with open('ranges.txt','w') as f:
    for a,b in ranges: print(a,b,file=f)
