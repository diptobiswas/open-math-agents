"""Check the uncovered q=1 (mod 60) branch of the Shevelev quadruple.
Run with python-flint 0.8+: python residual_search.py 9000000000
The bound is on r, where q=2r-1. Output a histogram of first witnesses.
"""
import argparse
from collections import Counter
from math import isqrt
from flint import fmpz


def primes_through(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for i in range(2, isqrt(limit) + 1):
        if prime[i]:
            prime[i*i::i] = bytes((limit-i*i)//i+1)
    return [p for p in range(2, limit+1) if prime[p]]


def quadruple(r):
    q = 2*r-1
    return r, q, q*q-q+1, q**3-2


def candidates(bound, limit=1500):
    # For small values a sieving prime could equal a term; test these directly.
    yield from range(31, min(bound, limit)+1, 30)
    roots = []
    for p in primes_through(limit):
        if p < 7:
            continue
        for j in range(p):
            if any(n % p == 0 for n in quadruple((30*j+1) % p)):
                roots.append((p, j))
    end = (bound-1)//30+1
    for start in range((limit-1)//30+1, end, 1_000_000):
        size = min(1_000_000, end-start)
        ok = bytearray([1])*size
        for p, j in roots:
            offset = (j-start) % p
            if offset < size:
                ok[offset::p] = bytes((size-1-offset)//p+1)
        for i in range(size):
            if ok[i]:
                yield 30*(start+i)+1


def divisors(n):
    factors = fmpz(n).factor()
    ds = [1]
    for p, exponent in factors:
        ds = [d*int(p)**e for d in ds for e in range(exponent+1)]
    return ds


def witness(m, upper):
    for k in range(4, min(upper,(m-2)//2)+1):
        found = [d for d in divisors(m+k) if d>1 and (m+d) % k == 0]
        if len(found) >= 4:
            ds = sorted(found)[:4]
            assert len(set(ds)) == 4 and all(d>1 and (m+k)%d == (m+d)%k == 0 for d in ds)
            return k, ds
    return None


def run(bound, upper):
    counts = Counter()
    for r in candidates(bound):
        values = quadruple(r)
        if not all(fmpz(v).is_prime() for v in values):
            continue
        result = witness(values[-1],upper)
        if result:
            counts[result[0]] += 1
        else:
            counts[0] += 1
            print('unresolved',r,values[-1],flush=True)
    print('r <=',bound,'total',sum(counts.values()),'first k counts',sorted(counts.items()),flush=True)

if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bound',type=int); parser.add_argument('--max-k',type=int,default=2000)
    args=parser.parse_args();run(args.bound,args.max_k)
