"""Enclose products of two disjoint paths using all prefixes ending at a small recipient."""
from bisect import bisect_left
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from semiprime_support_census import prime_power


@lru_cache(maxsize=100000)
def predecessor(q):
    return prime_power(2*q-1)


def endpoints(c):
    sieve = bytearray([1])*(c+1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(c)+1):
        if sieve[p]:
            start=p*p
            sieve[start::p] = bytes((c-start)//p+1)
    return [p for p in range(7,c+1,2) if sieve[p]]


def prices(end, blocked):
    values = {F(1): frozenset()}
    for q in end:
        if q in blocked:
            continue
        used={q}
        g=F(1)
        while (pp:=predecessor(q)) is not None:
            p,_=pp
            if p<=5 or p in blocked or p in used:
                break
            g*=F(2*q,2*q-1)
            used.add(p)
            # A positive rational gain has only one numerator power of 2;
            # possible equal prices must retain all compatible vertex sets.
            if g in values and values[g]!=frozenset(used):
                raise ArithmeticError(('two different prefixes have the same price',g))
            values[g]=frozenset(used)
            q=p
    return sorted(values),values


def below(target, vals, sets):
    best=F(0)
    witness=None
    for a in reversed(vals):
        if a*a<target and a*a<=best:
            break
        if a>=target:
            continue
        j=bisect_left(vals,target/a)-1
        j=min(j,bisect_left(vals,a))
        while j>=0:
            b=vals[j]
            v=a*b
            if v<=best:
                break
            if v<target and not sets[a]&sets[b]:
                best=v
                witness=a,b
                break
            j-=1
    return best,witness


def tail(c,k):
    n,ct=3,0
    while n<c:
        n*=3
        ct+=1
    return (1+F(1,c))**(ct*k)*F(4*c,4*c-3*k)


def investigate(c):
    end=endpoints(c)
    for b in [7,19]:
        chain=[b]
        g=F(1)
        while True:
            t=F(5,4)/((1+F(1,b))*g)
            vals,sets=prices(end, set(chain))
            best,wit=below(t,vals,sets)
            gap=1-best/t
            print('C',c,'known chain',chain,'target',t,'prefix count',len(vals),'relative gap',float(gap),
                  'tail excess',float(tail(c,2)-1),'witness',tuple(sets[u] for u in wit),flush=True)
            pp=predecessor(chain[-1])
            if not pp or pp[0]<=5 or pp[0] in chain: break
            g*=F(2*chain[-1],2*chain[-1]-1)
            chain.append(pp[0])


if __name__=='__main__':
    import sys
    investigate(int(sys.argv[1]))
