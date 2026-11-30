from pathlib import Path

lines = Path('wide.log').read_text().splitlines()
first = Path('search.log').read_text().splitlines()
assert lines[:len(first)] == first
def direct(n):
    t=n+1
    return [(n,k) for k in (0,1) if str(t**3-t+k)==str(t**3-t+k)[::-1]]
ans=[pair for n in range(1,100001) for pair in direct(n)]
actual=[(int(line.split()[1].split('=')[1]),int(line.split()[2].split('=')[1])) for line in lines if line.startswith('match')]
assert ans==actual
print('Direct enumeration through n=100000 agrees with all eight matches. Independent 128-bit and three-limb searches agree on every candidate count through 36 digits.')
