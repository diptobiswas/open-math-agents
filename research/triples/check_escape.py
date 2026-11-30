"""Check a simultaneous Chinese-remainder escape from every listed family."""
import json
from pathlib import Path
certificate=json.loads(Path('avoider-9000.json').read_text())
r=int(certificate['a']);period=int(certificate['modulus'])
table=json.loads(Path('families.json').read_text())
assert len(table)==3349 and sum(map(len,table.values()))==32324
assert 0<=r<period and all(period%int(m)==0 and str(r%int(m)) not in rows for m,rows in table.items())
print("Verified an entire residue class missing every listed progression.")
