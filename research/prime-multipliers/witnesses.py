"""For each requested least multiplier report the first prime found in increasing order."""
from math import isqrt
from sys import argv
K, P = map(int, argv[1:])
limit = max(P+6*K, isqrt((6*K+1)*(P+6*K))+1)
table = bytearray(b'\1')*(limit+1)
table[:2] = bytes(2)
for q in range(2,isqrt(limit)+1):
    if table[q]:
        table[q*q::q]=bytes((limit-q*q)//q+1)
primes = [q for q in range(2,limit+1) if table[q]]
def prime(x):
    if x<=limit:
        return bool(table[x])
    for q in primes:
        if q*q>x: return True
        if x%q==0: return False
    raise AssertionError('trial divisor table exhausted')
found={}
for p in primes:
    if p<5 or p>P: continue
    for k in range(1,K+1):
        t=6*k
        q=p+t
        if table[q] and prime(t*p+q) and prime(t*p-q) and prime(t*q+p) and prime(t*q-p):
            found.setdefault(k,p)
            break
    if len(found)==K:break
for k,p in sorted(found.items()):print(k,p)
if len(found)!=K:raise SystemExit(f'missing {set(range(1,K+1))-found.keys()}')
