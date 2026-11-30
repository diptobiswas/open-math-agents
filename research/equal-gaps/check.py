from pathlib import Path
from math import isqrt
import subprocess

small = 150000
a = 1
matches=[]
for k in range(1,small+1):
    while a**3 < k*k:
        a+=1
    b=isqrt(k**3)
    b+=b*b<k**3
    if a**3-k*k == b*b-k**3:
        matches.append((k,a,b,b*b-k**3))
actual=[tuple(map(int,line.split())) for line in subprocess.check_output(['./scan',str(small)],text=True).splitlines()]
assert actual==matches
full=[tuple(map(int,line.split())) for line in Path('scan10b.txt').read_text().splitlines()]
assert [(k,v) for k,_,_,v in full if v]==[(68,289),(120,1225)]
assert [k for k,_,_,v in full if not v]==[t**6 for t in range(1,47)]
assert 'Exhausted 1 through 10000000000' in Path('scan10b.log').read_text()
print(len(full),'matches overall',[(k,v) for k,_,_,v in full if v])
