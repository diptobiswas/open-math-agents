from fractions import Fraction as Q
from math import gcd,isqrt
# If the reduced denominator of sum(cofactors^2)/det(A)^2 is 9763,
# both distinct primes 13 and 751 divide the determinant.
assert 13*751==9763 and all(751%p for p in range(2,isqrt(751)+1))
assert gcd(83369851038,9763)==1
cofactor_bound=Q(18**9,2**17)
cap=324*cofactor_bound**2/9763**2
assert cap < Q(83369851038,9763)
print("Upper bound",cap,"is less than the reported score.")
