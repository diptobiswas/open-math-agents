"""Check all block counts by Witt's formula, and sums by direct rotations through length 15."""
from itertools import product
from pathlib import Path

lines=Path('enumeration.log').read_text().splitlines()
assert [x for x in lines if x.startswith('match ')] == ['match 1 1 1']
rows=[tuple(map(int,(s[1],s[3],s[5]))) for l in lines if l.startswith('length ') for s in [l.split()]]
primitive={}
previous=0
total=0
for length,count,aggregate in rows:
    primitive[length]=2**length-sum(v for d,v in primitive.items() if length%d==0)
    assert primitive[length] == length*(count-previous)
    previous=count
    if length>15:continue
    for digits in product('12',repeat=length):
        w=''.join(digits)
        if all(w<w[k:]+w[:k] for k in range(1,length)):
            total+=int(w)
    assert total==aggregate
print('All thirty counts and all fifteen small sums agree.')
