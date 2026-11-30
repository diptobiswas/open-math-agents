from pathlib import Path
from math import prod
import sys,json
def verify(a,L,r,n,M,res):
 assert 0<r and 0<n and n%M==res
 assert a[0]*a[1]*a[2]==L**3 and sum(a)==M
 values=[v*(r+i) for i,v in enumerate(a)]
 assert all(x%L==0 for x in values)
 assert sum(values)//L==n
 x=[x//L for x in values]
 assert sum(x)==n and prod(x)==r*(r+1)*(r+2)
 return n
def run(X):
 families=json.loads(Path('families.json').read_text());covered=bytearray(X+1)
 for m,classes in families.items():
  M=int(m)
  for res,(a,b,c,L,r,n) in classes.items():
   verify((a,b,c),L,r,n,M,int(res))
   if n<=X:covered[n::M]=b'\1'*((X-n)//M+1)
 holes=[]
 i=covered.find(b'\0',15)
 while i!=-1:
  holes.append(i);i=covered.find(b'\0',i+1)
 print('limit',X,'remaining',len(holes),'sample',holes[:80],flush=True)
 Path('gaps-'+str(X)+'.json').write_text(json.dumps(holes))
if __name__=='__main__':run(int(sys.argv[1]))
