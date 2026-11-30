"""Check the prime endpoint formula with exact integer arithmetic."""
from bisect import bisect_right
from math import isqrt

limit = 10_000
sieve = bytearray([1]) * (2 * limit + 1)
sieve[:2] = bytes(2)
for d in range(2, isqrt(len(sieve) - 1) + 1):
    if sieve[d]:
        sieve[d * d::d] = bytes(len(range(d * d, len(sieve), d)))
primes = [n for n, is_prime in enumerate(sieve) if is_prime]
count = 0
examples = {}
last = -1
for p in primes[1:bisect_right(primes, limit)]:
    endpoint = p + 2 + isqrt(8 * p)
    assert endpoint > last
    last = endpoint
    greatest = 0
    for q in primes[:bisect_right(primes, 2 * limit)]:
        c = 1 + isqrt(p * q - 1)
        gap = c * c - p * q
        passes = isqrt(gap) ** 2 == gap
        if q >= p:
            count += 1
            assert passes == (q <= endpoint), (p, q)
        if passes:
            greatest = q
    assert greatest == primes[bisect_right(primes, endpoint) - 1]
    if p in (3, 101, 1009, 9973):
        examples[p] = (endpoint, greatest)
print(count, "prime pairs tested with q >= p")
print("p, floor of endpoint, largest qualifying prime")
for p, (endpoint, q) in examples.items():
    print(p, endpoint, q)
