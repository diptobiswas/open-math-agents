from itertools import product

def digits(x):
    return set(str(x))

def small(x, with_zero):
    extra = {"0"} if with_zero else set()
    return all(len(digits(x**p) | extra) == p for p in (2, 3, 4))

plain = [x for x in range(1, 10000) if x % 10 and small(x, False)]
scaled = [x for x in range(1, 10000) if x % 10 and small(x, True)]
assert plain == [6, 8, 15] and scaled == []
print("Small cores:", plain, "zero-appended:", scaled)
roots = list(range(1, 10))
for j in range(2, 9):
    q = 10**(j-1)
    roots = [r+h*q for r in roots for h in range(10)
             if all(len(set(f"{pow(r+h*q,p,10*q):0{j}d}")) <= p for p in (2,3,4))]
    print(j, len(roots))
for r in roots:
    t = {1: 1, 4: 2, 9: 3}[r*r % 10]
    assert set(f"{r*r % 10**8:08d}") == {"0", str(t*t)}
    assert r*r % 100000 == t*t
    assert (r-t)%10000 == 0 or (r+t)%10000 == 0
assert len(roots) == 37
# The tens digit at the quadratic correction, allowing either incoming carry.
critical = {(7+carry+i+5*j) % 10 for carry,i,j in product(range(2),repeat=3)}
assert critical.isdisjoint({0,1,5,6})
print("Critical digit:",sorted(critical))
