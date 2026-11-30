"""Recompute sample A192393 values using integer interval endpoints."""
from bisect import bisect_left
from math import isqrt, log, sqrt


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            first = p * p
            sieve[first::p] = bytes(1 + (limit - first) // p)
    return [p for p in range(2, limit + 1) if sieve[p]]


def direct_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def main():
    limit = 1_000_000
    primes = primes_through(limit)
    products = []
    for i, p in enumerate(primes):
        if p * p > limit:
            break
        for j in range(i, len(primes)):
            s = p * primes[j]
            if s > limit:
                break
            products.append(s)
    products.sort()
    assert len(set(products)) == len(products)
    initial = []
    print("index semiprime count proposed_scale corrected_scale")
    for n, s in enumerate(products, 1):
        a = bisect_left(primes, s) - bisect_left(primes, s - isqrt(s))
        if n <= 14:
            initial.append(a)
        if s <= 5000:
            independent = sum(direct_prime(q) and (s-q)**2 <= s
                              for q in range(max(2,s-isqrt(s)-2),s))
            assert a == independent
        if n in (100, 1000, 10000, 100000):
            ln = log(n)
            print(n, s, a, f"{sqrt(n*log(ln)/ln**3):.4f}",
                  f"{sqrt(n/(ln*log(ln))):.4f}")
    assert initial == [2,1,1,1,2,1,2,1,1,1,2,2,1,1]


if __name__ == "__main__":
    main()
