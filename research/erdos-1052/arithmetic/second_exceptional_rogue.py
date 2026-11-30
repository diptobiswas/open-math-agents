"""A rational interval enclosure for one path with terminal above 1000."""
from bisect import bisect_left,bisect_right
from fractions import Fraction as F
from functools import cache
from semiprime_last_path import oddpart,tail as core_tail
from semiprime_path_pairs import endpoints,tail
from semiprime_localized_prefixes import options
from semiprime_support_census import prime
from three_exceptional_frontier import root_paths,ratio

C=100_000
H=50_000
MINIMUM=1000
EPS=F(1,10**15)

@cache
def tables():
    rows=[]
    for b in endpoints(H):
        if b<=MINIMUM:continue
        for g,used in root_paths(b):
            x=b
            while F(1,x)>EPS:
                if not prime((x+1)//2):
                    y=g*ratio(x);rows.append((y,y,used,b,x))
                x*=b
            rows.append((g,g*(1+EPS),used,b,0))
    rows.sort(key=lambda row:row[0])
    end=endpoints(C)
    vals,info=options(end,set(),C)
    return [row[0] for row in rows],rows,vals,info

def possible(lo,hi,blocked,required):
    lo=F(lo);hi=F(hi);required=frozenset(required)
    if lo>=hi:return False
    values,rows,vals,info=tables()
    for _,upper,used,b,x in rows[bisect_left(values,lo/(1+EPS)):bisect_left(values,hi)]:
        if upper>=lo and not blocked&used and required<=used:return True
    # The full terminal is now >H. Split after the last recipient <=C.
    common=tail(C,1)
    if common*ratio(H)>=lo:return True
    def walk(p,g,used):
        if g>=hi:return False
        if g>=lo:return True
        if p>H and required<=used:
            xmax=int(1/(lo/g-1))
            x=p
            while x<=xmax:
                if g*ratio(x)<hi and not prime((x+1)//2):return True
                x*=p
        e=1
        while True:
            x=p**e;r=(x+1)//2;c=oddpart(r-1)
            if g*core_tail(c)*ratio(max(H,2*c+1))<lo:return False
            if r>C and r not in used and r not in blocked and prime(r):
                if walk(r,g*ratio(x),used|{r}):return True
            e*=2
    start=bisect_left(vals,lo/(common*ratio(H)))
    for g in vals[start:bisect_left(vals,hi)]:
        used,q=info[g]
        if q and not used&blocked and walk(q,g,used):return True
    return False
