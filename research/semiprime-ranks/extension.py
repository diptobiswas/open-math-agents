"""Continue the rigorously excluded interval beyond the requested 10^17."""
from large import bounds,nodes,prefix,pi_bounds
from math import isqrt
while nodes[-1]<isqrt(10**21):
    t=nodes[-1]
    nodes.append(t+max(1,t//100))
    prefix.append(pi_bounds(nodes[-1]))
x=10**17;lo,hi=bounds(x);steps=0
while x<10**21:
    # Shrink the last few steps as the lower-rank margin approaches zero.
    step=min(x//100,max(1,(11*lo-x)//2))
    y=min(10**21,x+step)
    lo_y,hi_y=bounds(y)
    if not(7*hi_y<x and y<11*lo):break
    steps+=1;x,lo,hi=y,lo_y,hi_y
assert x >= 32993375328639600570
print('Covered all integer values from 10^17 through',x,'in',steps,'additional intervals.')
print('End rank bounds',lo,hi)
