"""Exhaust connected houses modulo translation; also test explicit larger witnesses."""
from math import isqrt
E={(1,0),(-1,0),(0,1),(0,-1)}
def add(A,B):return {(x+u,y+v) for x,y in A for u,v in B}
def bd(A):return add(A,E)-A
def buf(A,g):return add(A,{(u,v) for u in range(-g,g+1) for v in range(-g,g+1)})
def normalized(A):
    l=min(x for x,y in A);b=min(y for x,y in A)
    return tuple(sorted((x-l,y-b) for x,y in A))
def predicted(n,g):return 3+isqrt(8*n-5)+8*g
def span(A):
    u,v=zip(*[(x+y,x-y) for x,y in A])
    return max(u)-min(u)+max(v)-min(v)
def centered(size):return range(-(size-1)//2 if size else 0, -(size-1)//2+size if size else 0)
def compress(A):
    rows={y for x,y in A}
    B={(x,y) for y in rows for x in centered(sum(b==y for a,b in A))}
    return {(x,y) for x in {a for a,b in B} for y in centered(sum(a==x for a,b in B))}
def exhaustive():
    houses={((0,0),)}
    for n in range(1,10):
        best=[10**8]*4;out=set()
        for t in houses:
            A=set(t);R=compress(A)
            assert len(bd(R))<=len(bd(A))
            for g in range(4):
                B=buf(A,g);p=len(bd(B))
                assert p>=span(B)+4 and span(B)==span(A)+8*g
                assert len(bd(buf(R,g)))==len(bd(R))+8*g
                best[g]=min(best[g],p)
            if n<9:
                out.update(normalized(A|{v}) for v in bd(A))
        assert best==[predicted(n,g) for g in range(4)]
        print(n,len(houses),*best,flush=True);houses=out
def sweep():
    A={(0,0)}
    for r in range(1,20):
        x,y=r,0
        for dx,dy in [(-1,1),(-1,-1),(1,-1),(1,1)]:
            for j in range(r):
                x+=dx;y+=dy;A.add((x,y))
                p=len(bd(A))
                assert p==predicted(len(A),0)
                if len(A)%11==0:
                    for g in [1,3,5]:assert len(bd(buf(A,g)))==predicted(len(A),g)
    print('Checked growing diamond witnesses through',len(A))
if __name__=='__main__':exhaustive();sweep()
