"""Reproduce the finite comparisons in the positivity proof for OEIS A337247."""
from fractions import Fraction
from math import comb

def signed_inner(k):
    return sum((-1)**j * 20**(k-j) * comb(k, j) *
               comb(k+2*j, 2*j) * comb(2*j, j) for j in range(k+1))

def main():
    cutoff = 50
    sums = []
    partial = Fraction(0)
    for k in range(cutoff):
        partial += Fraction((4*k+1) * comb(2*k, k) * signed_inner(k), 160**k)
        sums.append(partial)
    tail_bound = (20*cutoff + 85) * Fraction(4, 5)**cutoff
    assert min(sums) == 1
    assert tail_bound < Fraction(1, 50)
    print(f"Minimum of S_1 through S_{cutoff}: {min(sums)}")
    print(f"S_{cutoff}: {partial}")
    print(f"Absolute tail bound: {tail_bound}")

if __name__ == "__main__":
    main()
