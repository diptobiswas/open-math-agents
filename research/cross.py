"""Consume the C++ sieve output. Only elementary compositeness and divisor witnesses certify exclusions."""
import sys
from collections import Counter
from math import prod
from flint import fmpz

counts = Counter()
eliminated = 0
for line in sys.stdin:
    r = int(line)
    q = 2*r-1
    m = q**3-2
    # A failed Fermat test at any of these bases proves compositeness as n>7.
    if any(pow(a,n-1,n) != 1 for n in (r,q,q*q-q+1,m) for a in (2,3,5,7)):
        eliminated += 1
        continue
    for k in range(4,11):
        factors = [(int(p),e) for p,e in fmpz(m+k).factor()]
        ds = {1}
        for p,e in factors:
            ds = {d*p**i for d in ds for i in range(e+1)}
        cert = sorted(d for d in ds if d>1 and (m+d)%k == 0)[:4]
        if len(cert) == 4:
            assert all((m+k)%d == (m+d)%k == 0 for d in cert)
            assert cert[0]>1 and all(a<b for a,b in zip(cert,cert[1:])) and 2<=k<=(m-2)//2
            counts[k] += 1
            break
    else:
        raise ArithmeticError(('uncertified candidate', r))
print('Fermat compositeness witnesses:',eliminated,'four-divisor witnesses:',sorted(counts.items()))
