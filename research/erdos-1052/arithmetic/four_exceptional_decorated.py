"""Enumerate the smallest remaining terminal and its entire incoming path."""
from fractions import Fraction as F
from semiprime_last_path import oddpart,prefixes,exit_bound,tail
from semiprime_path_pairs import endpoints
from semiprime_support_census import prime
from three_exceptional_frontier import ratio,possible_powers,root_paths

class NeedsRefinement(Exception):
    pass

def candidates(T,B,U,count,minimum,maximum,blocked):
    # U bounds the product of the other count-1 good paths.
    result=set();margin=T/(B*U)
    H=maximum
    if margin>1:
        h=8
        while h<maximum and ratio(h)**count>=margin:h*=2
        H=min(maximum,h)
    if H<maximum and maximum<=3_500_000 and exit_bound(4_194_304)>=margin/ratio(H)**count:
        H=maximum
    if H>4_000_000:raise NeedsRefinement(("terminal range",H,maximum))
    for y,b in possible_powers(H):
        if y<=minimum or b in blocked:continue
        for gain,used in root_paths(b):
            if used&blocked or gain*ratio(y)>=T:continue
            if gain*ratio(y)**count*U*B<T:continue
            result.add((y,b,gain,used))
    if H==maximum:return result
    pathlow=margin/ratio(H)**count
    assert pathlow>1
    cutoff=16
    while exit_bound(cutoff)>=pathlow:cutoff*=2
    if cutoff>8_000_000:raise NeedsRefinement(("recipient range",cutoff,maximum))
    def walk(b,g,used):
        c=oddpart(b-1)
        if g>=T or g*tail(c)*ratio(max(H,2*c+1))**count*B*U<T:return
        y=b
        while y<=maximum:
            if (y>max(H,minimum) and not prime((y+1)//2) and g*ratio(y)<T
                    and g*ratio(y)**count*B*U>=T):
                result.add((y,b,g,used))
            y*=b
        e=1
        while True:
            q=(1+b**e)//2;c=oddpart(q-1)
            if 2*c+1>maximum or g*tail(c)*ratio(max(H,2*c+1))**count*B*U<T:return
            if q>5 and q not in used and q not in blocked and prime(q):
                walk(q,g*F(2*q,2*q-1),used|{q})
            e*=2
    for q in endpoints(cutoff):
        if q not in blocked:
            for g,used,rows in prefixes(q,blocked):
                if not any(r<=cutoff for _,_,r in rows[:-1]):
                    walk(q,g,used)
    return result
