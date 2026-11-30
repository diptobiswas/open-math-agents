"""Verify the delivered table independently with FLINT's proven primality test."""
from pathlib import Path
from flint import fmpz

def works(p, j):
    q = p + 6*j
    d = q-p
    return all(fmpz(x).is_prime() for x in (q, p*d+q, p*d-q, q*d+p, q*d-p))

rows = [list(map(int,line.split())) for line in Path(__file__).with_name('witnesses-100.log').read_text().splitlines()]
assert [j for j,_ in rows] == list(range(1,101))
for k,p in rows:
    assert fmpz(p).is_prime() and works(p,k)
    assert all(not works(p,j) for j in range(1,k))
print('Verified the first successful multiplier for all 100 listed primes with FLINT is_prime.')
