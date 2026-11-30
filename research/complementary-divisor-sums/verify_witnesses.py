"""Replay all final witnesses and independently verify the sharp case."""
from itertools import combinations
from math import isqrt, prod
from pathlib import Path

rows = [tuple(map(int, line.split())) for line in Path(__file__).with_name("cert.txt").read_text().splitlines()]
assert len(rows) == len({m for m, _, _, _ in rows}) == 2534
for m, d, p, quotient in rows:
    assert 1 <= m <= 2_000_000_000
    assert 2 * m % d == 0
    assert d + 2 * m // d == p * quotient
    assert 1 < p <= 229 and quotient > 1

m = 1_448_779_515
factors = [3, 5, 59, 157, 10427]
assert prod(factors) == m
prime = lambda n: n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))
assert all(prime(p) for p in factors)
sums = [d + 2*m//d for k in range(6) for cells in combinations(factors, k) for d in [prod(cells)]]
assert len(set(sums)) == 32
least = min(p for p in range(2, 230) if any(v % p == 0 for v in sums))
assert least == 229 and sums.count(229 * 2707) == 1
print("Verified 2534 exclusion witnesses, 32 factor pairs and sharp least divisor 229.")
