from large import bounds
from pathlib import Path

C=44690979000
runs=[(10**7,44666835097,5,7),(44714948774,10**17,7,11)]
def intervals():
    for start,stop,p,q in runs:
        x=start
        while x<stop:
            y=min(stop,x+max(1,min(x,abs(x-C))//128))
            yield x,y,p,q
            x=y

if __name__=='__main__':
    exact={}
    if Path('mesh-ranks.txt').exists():
        exact=dict(tuple(map(int,l.split())) for l in Path('mesh-ranks.txt').read_text().splitlines())
    pending=set();count=[0,0]
    memo={}
    for x,y,p,q in intervals():
        count[p==7]+=1
        if x not in memo:memo[x]=bounds(x)
        if y not in memo:memo[y]=bounds(y)
        if p*memo[y][1]<x and y<q*memo[x][0]:continue
        assert 10**9<x<=y<10**11
        pending.update([x,y])
        if exact:assert p*exact[y]<x and y<q*exact[x],(x,y,p,q)
    Path('mesh-queries.txt').write_text(''.join(str(n)+'\n' for n in sorted(pending)))
    print('geometric intervals',count,'exact ranks needed',len(pending),'verified',bool(exact))
