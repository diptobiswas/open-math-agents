"""Exact search for a placement of a prescribed set of oblongs."""
from functools import lru_cache
from math import isqrt

def place(labels):
    area=sum(k*(k+1) for k in labels)
    s=isqrt(area)
    if s*s != area: return None
    @lru_cache(None)
    def solve(profile, remain):
        if not remain: return ()
        y=min(profile); x=profile.index(y)
        end=x
        while end<s and profile[end]==y: end+=1
        for k in reversed(remain):
            for w,h in [(k,k+1),(k+1,k)]:
                if x+w>end or y+h>s: continue
                items=tuple(t for t in remain if t!=k)
                sub=solve(profile[:x]+(y+h,)*w+profile[x+w:],items)
                if sub is not None:return ((k,x,y,w,h),)+sub
        return None
    return solve((0,)*s,tuple(sorted(labels)))

def audit(tiles):
    s=isqrt(sum(w*h for _,_,_,w,h in tiles)); used=set()
    for k,x,y,w,h in tiles:
        assert sorted([w,h])==[k,k+1] and 0<=x<=s-w and 0<=y<=s-h
        for i in range(x,x+w):
            for j in range(y,y+h):
                assert (i,j) not in used
                used.add((i,j))
    assert len(used)==s*s and len(set(t[0] for t in tiles))==len(tiles)
    return s

if __name__=='__main__':
    positions=place([2,3,4,5,6,7,9]); print(audit(positions),positions)
