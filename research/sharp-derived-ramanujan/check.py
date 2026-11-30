"""Exact finite certificate for T. D. Noe's 2-Ramanujan prime inequality."""
from itertools import accumulate
from math import isqrt

def prime_counts(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes(len(sieve[p*p::p]))
    return list(accumulate(sieve))

cutoff = 941
analytic_cutoff = 131072
pc = prime_counts(analytic_cutoff)
assert all(7 * pc[x//2] <= 4 * pc[x] for x in range(cutoff, analytic_cutoff+1))
assert all(pc[x] <= 2 * pc[x//2] for x in range(470, analytic_cutoff+1))
half = [pc[x] - pc[x//2] for x in range(cutoff + 1)]
tail = [0] * len(half)
witness = [0] * len(half)
for x in range(cutoff, -1, -1):
    witness[x] = x if x == cutoff or half[x] <= tail[x+1] else witness[x+1]
    tail[x] = half[witness[x]]
cap = 3 * pc[cutoff] // 7
for x in range(cutoff):
    assert pc[x]//7 + tail[x//2] <= min(tail[x],cap)
assert (tail[148], tail[74], pc[148], pc[149]) == (13,9,34,35)
# The test for a strict improvement is at the integer immediately before p_(7n).
small_primes = [x for x in range(2,cutoff+1) if pc[x] > pc[x-1]]
equalities = {}
for n in range(1, len(small_primes)//7 + 1):
    prime = small_primes[7*n-1]
    x = prime-1
    if min(tail[x],cap)-tail[x//2] < n:
        assert tail[x] <= cap and tail[x//2] <= cap
        assert tail[x]-tail[x//2] < n
        equalities[n] = prime
assert equalities == {5:149, 7:227}
if __name__ == '__main__':
    print('dyadic inequalities verified up to', analytic_cutoff)
    print('finite two-level certificate verified for', cutoff, 'starting values')
    print('pi(941) =', pc[cutoff], 'tail floor =', cap)
    print('all equality cases:', equalities)
    i = 0
    intervals = []
    while i < cutoff:
        j = i
        while j + 1 < cutoff and pc[j+1]//7 + tail[(j+1)//2] <= min(cap,tail[i]):
            j += 1
        u = pc[j]//7 + tail[j//2]
        intervals.append((i,j,witness[j//2],u))
        i=j+1
    print(intervals)
