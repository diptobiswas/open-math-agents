"""Compute the best lower product of three disjoint path prefixes."""
from bisect import bisect_left, bisect_right
from fractions import Fraction as F
from semiprime_path_pairs import endpoints,prices,tail
from three_exceptional_frontier import ratio,root_paths


def below3(T,vals,sets):
    best=F(1);witness=(F(1),)*3
    last=bisect_left(vals,T)-1
    for i in range(last,-1,-1):
        a=vals[i]
        if a**3<=best:break
        sub=T/a
        j=min(i,bisect_left(vals,sub)-1)
        for k in range(j,-1,-1):
            b=vals[k]
            if a*b*b<=best:break
            if sets[a]&sets[b]:continue
            blocked=sets[a]|sets[b]
            h=min(k,bisect_left(vals,sub/b)-1)
            while h>=0:
                c=vals[h];v=a*b*c
                if v<=best:break
                if not sets[c]&blocked:
                    best=v;witness=(a,b,c);break
                h-=1
    return best,witness


if __name__=='__main__':
    import sys
    c=int(sys.argv[1]);end=endpoints(c)
    for b in (7,19):
        for g,blocked in root_paths(b):
            T=F(5,4)/(ratio(b)*g)
            vals,sets=prices(end,blocked)
            best,row=below3(T,vals,sets)
            print('known chain',sorted(blocked),'target',T,'relative gap',float(1-best/T),
                  'tail excess',float(tail(c,3)-1),'witness',[sorted(sets[v]) for v in row],flush=True)
