from itertools import product

def digits(x):
    return set(str(x))

def check(x, padded=False):
    extra = {"0"} if padded else set()
    return all(len(digits(x**p) | extra) == p for p in (2,3))

roots = list(range(1,10))
upper = []
small = []
padded = []
for j in range(1,15):
    q=10**(j-1)
    if j>1:
        roots = [r+h*q for r in roots for h in range(10)
                 if all(len(set(f"{pow(r+h*q,p,10*q):0{j}d}"))<=p for p in (2,3))]
    if j<=7:
        for r in roots:
            if r>=q and len(digits(r*r))<=2 and len(digits(r**3))<=3: upper.append(r)
            if r>=q and check(r): small.append(r)
            if r>=q and check(r,True): padded.append(r)
assert sorted(small)==[5,6,8,9,15,173] and padded==[3]
assert len(roots)==97
groups=[0,0,0]
for r in roots:
    s=set(f"{r*r%10**14:014d}")
    c=set(f"{r**3%10**14:014d}")
    if (s,c)==(set("56"),set("269")):
        groups[1]+=1
    elif (s,c)==(set("89"),set("037")):
        groups[2]+=1
    else:
        t={1:1,4:2,9:3}[r*r%10]
        assert s=={"0",str(t*t)} and r*r%100000==t*t
        assert r%10000 in (t,10000-t)
        groups[0]+=1
for sq,cu in [("56","269"),("89","037")]:
    for p in map(lambda d:int("".join(d)),product(sq,repeat=3)):
        for pair in product(cu,repeat=2):
            if pair[0]=="0":continue
            q=int("".join(pair))
            for d in range(10):
                assert not (p**3<(q+1)**2*10**d and q*q*10**d<(p+1)**3)
print("Small cores",sorted(small),"zero-appended",padded,"14-place residue counts",groups)

assert sorted(upper)==[1,2,3,4,5,6,7,8,9,11,15,173]
print('Upper-bound classification',sorted(upper))
