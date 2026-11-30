"""Find and verify a witness from the table created by progressions.py."""
import json,sys
from math import prod
from pathlib import Path

def witness(n,table):
    for m,entries in table.items():
        step=int(m)
        data=entries.get(str(n%step))
        if data is None:continue
        a,b,c,d,r0,n0=data
        if n<n0:continue
        r=r0+(n-n0)//step*d
        scaled=[a*r,b*(r+1),c*(r+2)]
        assert all(x%d==0 for x in scaled)
        values=[x//d for x in scaled]
        assert min(values)>0 and r>0 and sum(values)==n and prod(values)==r*(r+1)*(r+2)
        return values,r
if __name__=='__main__':
    table=json.loads(Path('families.json').read_text())
    for arg in sys.argv[1:]:print(arg,witness(int(arg),table))
