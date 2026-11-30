"""Replay the four-exception classification above the previously checked thresholds."""
from fractions import Fraction as F
from flint import fmpz
from four_exceptional_nine import verify as nine
from four_exceptional_five_tail import scan as five_tail
from four_exceptional_five_four import verify as five_four
from four_exceptional_last_two import scan
from four_exceptional_residual import run

def verify():
    nine()
    assert not five_tail(5)
    assert (5**3+1)%9==0
    five_four()
    assert not scan(2)
    rows=scan(1)
    expected={
        ('third',7,31,frozenset({31,61,7}),F(2135,2048),None),
        ('second',7,frozenset({13,7}),F(65,64),None),
        ('third',19,31,frozenset({19,37,73,11,61,31}),F(8833,8192),None)
    }
    assert set(rows)==expected
    for i in range(3):
        assert not run(i)
    # The small-exponent and small-exceptional-base inputs are independent.
    # In the bounded census only Wall's number exceeds 87360.
    known=[6,60,90,87360,146361946186458562560000]
    counts=[]
    for n in known:
        factors=fmpz(n).factor()
        assert __import__('math').prod(int(p**e+1) for p,e in factors)==2*n
        counts.append(sum(1 for p,e in factors if p>5 and not ((p**e+1)//2).is_prime()))
    assert counts==[0,0,0,1,5]
    print('known counts of exceptional primes above 5',counts)
    print('classification through four exceptional primes:',known[:4])
if __name__=='__main__':
    verify()
