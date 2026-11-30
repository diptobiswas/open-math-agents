"""Verify the two-billion exclusion by sieving products of the two largest primes."""
from collections import Counter
from itertools import combinations
from math import isqrt, prod

BOUND = 2_000_000_000
LIMIT = 229


def first_factor(n):
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            return p
    return n


def prime(n):
    return n > 1 and first_factor(n) == n


PRIMES = tuple(p for p in range(2, 512) if prime(p))


def divisors_of_squarefree(factors):
    return [prod(xs) for k in range(len(factors) + 1) for xs in combinations(factors, k)]


def prefixes():
    for a, b, c in combinations(PRIMES[1:], 3):
        if a * b * c**3 <= BOUND:
            yield a, b, c


def survivors(a, b, c):
    k = 2 * a * b * c
    hi = BOUND // (a * b * c)
    ds = divisors_of_squarefree([2, a, b, c])
    live = (1 << (hi + 1)) - (1 << (c*c + 1))
    for p in PRIMES:
        if p > LIMIT or not live:
            break
        banned = int(p <= c)
        for d in ds:
            if d % p:
                residue = -(k // d) * pow(d, -1, p) % p
                banned |= 1 << residue
        period = ((1 << p) - 1) ^ banned
        width = p
        while width <= hi:
            period |= period << width
            width *= 2
        live &= period
    while live:
        x = live.bit_length() - 1
        yield x
        live ^= 1 << x


def verify():
    counts = Counter()
    for a, b, c in prefixes():
        counts["prefixes"] += 1
        for x in survivors(a, b, c):
            counts["residuals"] += 1
            r = first_factor(x)
            q = x // r
            if r == x:
                counts["prime residual"] += 1
            elif r == q:
                counts["prime square"] += 1
            elif not prime(q):
                counts["at least three prime factors"] += 1
            elif r <= c:
                counts["out of order"] += 1
            else:
                fs = [2, a, b, c, r]
                n = prod(fs) * q
                assert 2 < a < b < c < r < q and n <= 2 * BOUND
                for d in divisors_of_squarefree(fs):
                    u, v = d*q, n//(d*q)
                    assert u*v == n and u+v > LIMIT
                    if any((u+v) % p == 0 for p in PRIMES if p <= LIMIT):
                        break
                else:
                    raise AssertionError(f"Unexcluded input {n//2}: {a,b,c,r,q}")
                counts["five-prime products excluded"] += 1
    return counts


if __name__ == "__main__":
    for label, n in verify().items():
        print(f"{label}: {n}")
