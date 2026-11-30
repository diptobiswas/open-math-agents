from itertools import product
from random import Random
from subprocess import check_output
from sympy import Poly, QQ, cancel, fraction, symbols
from sympy.integrals.rationaltools import ratint_ratpart

x = symbols("x")
samples = set(product(range(-2, 3), repeat=3))
samples.update([(1,-4,0),(0,2,1),(-4,1,2),(2,0,-4),(0,-5,1),(1,3,0),(-5,0,3),(3,1,-5)])
for m in range(5):
    samples.update([(0,-2*m-2,2*m+1),(2*m+1,0,0),(-2*m-2,0,0),(0,2*m+1,-2*m-2)])
rng = Random(304)
samples.update(tuple(rng.randint(-9, 9) for _ in range(3)) for _ in range(48))

for a,b,c in sorted(samples):
    f = (1-x**2)**a * (1+x-x**2)**b * (1-4*x-x**2)**c / x**(a+b+c+1)
    num, den = (Poly(v,x,domain=QQ) for v in fraction(cancel(f)))
    _, remainder = divmod(num, den)
    if remainder.is_zero:
        exact = True
    else:
        _, logarithmic = ratint_ratpart(remainder, den, x)
        exact = logarithmic == 0
    modular = check_output(["./poles", "--triple",str(a),str(b),str(c)],text=True).strip()=="1"
    if modular != exact:
        raise AssertionError((a,b,c,exact,modular))
print(f"Compared {len(samples)} triples against exact rational Hermite reduction.")
