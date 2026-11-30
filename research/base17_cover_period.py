"""A necessary period bound for a finite covering proof about base-17 F19*.

For a nonnegative integer t, let C(t) = (4105*17^(6t+3)-9)/16.
A periodic prime cover of period L assigns each residue class modulo L
a prime that divides C(t) throughout that class. This program proves that
every such positive L is at least 10,979,362,245,930. It uses only Python's
standard library. Run it with Python 3.9 or later, with assertions enabled.

A prime used by a cover is coprime to 2, 3 and 17. Comparing t and t+L
shows that the order of 17^6 modulo this prime divides L. The same argument
can be read at negative indices by clearing the power of 17 in the
denominator. For each of the nine sample indices, factor the resulting
numerator after removing 16. At least one of these prime factors must
have order dividing L. Combine the alternatives with least common multiples
and remove redundant multiples. The smallest remaining value is a necessary
lower bound. These nine samples do not themselves exhibit any cover.

The embedded certificate proves primality recursively using a primitive-root
witness and the full factorization of p-1, then verifies the exact orders.
The base-17 family is from Bright, Devillers and Shallit (2016):
https://doi.org/10.1080/10586458.2015.1064048 . The restriction k=6t+3 and
the family formula appear in the existing Left to Solve reduction.
"""
from functools import cache
from itertools import product
from math import gcd, lcm, prod

# Each entry maps a prime factor to the order of 17^6 modulo that prime.
SAMPLES = {0: {31: 5, 73: 4, 557: 139},
 1: {2711: 271, 11222870551: 1870478425},
 2: {11: 5, 37: 6, 1804399051972941313: 4698955864512868},
 3: {47: 23, 377157431799070277228451763: 62859571966511712871408627},
 6: {9277: 1546,
     26871601844391401704100888505581146462372734683: 13435800922195700852050444252790573231186367341},
 -1: {23: 11, 109: 6},
 -2: {53: 13, 1258597741: 104883145},
 -3: {11: 5, 12799: 2133, 11436354874843: 1906059145807},
 -6: {70117: 5843, 322933876590512543867881775719605749: 80733469147628135966970443929901437}}

# Each prime has a witness of order p-1 and the factorization of p-1.
PRIME_CERTIFICATES = {3: (2, {2: 1}),
 5: (2, {2: 2}),
 7: (3, {2: 1, 3: 1}),
 11: (2, {2: 1, 5: 1}),
 13: (2, {2: 2, 3: 1}),
 17: (3, {2: 4}),
 19: (2, {2: 1, 3: 2}),
 23: (5, {2: 1, 11: 1}),
 29: (2, {2: 2, 7: 1}),
 31: (3, {2: 1, 3: 1, 5: 1}),
 37: (2, {2: 2, 3: 2}),
 41: (6, {2: 3, 5: 1}),
 43: (3, {2: 1, 3: 1, 7: 1}),
 47: (5, {2: 1, 23: 1}),
 53: (2, {2: 2, 13: 1}),
 59: (2, {2: 1, 29: 1}),
 61: (2, {2: 2, 3: 1, 5: 1}),
 71: (7, {2: 1, 5: 1, 7: 1}),
 73: (5, {2: 3, 3: 2}),
 79: (3, {2: 1, 3: 1, 13: 1}),
 83: (2, {2: 1, 41: 1}),
 89: (3, {2: 3, 11: 1}),
 103: (5, {2: 1, 3: 1, 17: 1}),
 109: (6, {2: 2, 3: 3}),
 113: (3, {2: 4, 7: 1}),
 127: (3, {2: 1, 3: 2, 7: 1}),
 139: (2, {2: 1, 3: 1, 23: 1}),
 163: (2, {2: 1, 3: 4}),
 167: (5, {2: 1, 83: 1}),
 179: (2, {2: 1, 89: 1}),
 181: (2, {2: 2, 3: 2, 5: 1}),
 191: (19, {2: 1, 5: 1, 19: 1}),
 193: (5, {2: 6, 3: 1}),
 197: (2, {2: 2, 7: 2}),
 229: (6, {2: 2, 3: 1, 19: 1}),
 233: (3, {2: 3, 29: 1}),
 257: (3, {2: 8}),
 271: (6, {2: 1, 3: 3, 5: 1}),
 277: (5, {2: 2, 3: 1, 23: 1}),
 359: (7, {2: 1, 179: 1}),
 367: (6, {2: 1, 3: 1, 61: 1}),
 509: (2, {2: 2, 127: 1}),
 557: (2, {2: 2, 139: 1}),
 631: (3, {2: 1, 3: 2, 5: 1, 7: 1}),
 659: (2, {2: 1, 7: 1, 47: 1}),
 701: (2, {2: 2, 5: 2, 7: 1}),
 719: (11, {2: 1, 359: 1}),
 773: (2, {2: 2, 193: 1}),
 967: (5, {2: 1, 3: 1, 7: 1, 23: 1}),
 1019: (2, {2: 1, 509: 1}),
 1033: (5, {2: 3, 3: 1, 43: 1}),
 1181: (7, {2: 2, 5: 1, 59: 1}),
 1361: (3, {2: 4, 5: 1, 17: 1}),
 1831: (3, {2: 1, 3: 1, 5: 1, 61: 1}),
 2131: (2, {2: 1, 3: 1, 5: 1, 71: 1}),
 2711: (7, {2: 1, 5: 1, 271: 1}),
 2801: (3, {2: 4, 5: 2, 7: 1}),
 3067: (2, {2: 1, 3: 1, 7: 1, 73: 1}),
 5843: (2, {2: 1, 23: 1, 127: 1}),
 8867: (2, {2: 1, 11: 1, 13: 1, 31: 1}),
 9277: (5, {2: 2, 3: 1, 773: 1}),
 10639: (6, {2: 1, 3: 3, 197: 1}),
 12269: (2, {2: 2, 3067: 1}),
 12799: (13, {2: 1, 3: 4, 79: 1}),
 21673: (10, {2: 3, 3: 2, 7: 1, 43: 1}),
 24793: (5, {2: 3, 3: 1, 1033: 1}),
 24979: (2, {2: 1, 3: 1, 23: 1, 181: 1}),
 30707: (2, {2: 1, 13: 1, 1181: 1}),
 56081: (3, {2: 4, 5: 1, 701: 1}),
 70117: (2, {2: 2, 3: 1, 5843: 1}),
 86693: (2, {2: 2, 21673: 1}),
 112163: (2, {2: 1, 56081: 1}),
 124139: (2, {2: 1, 7: 1, 8867: 1}),
 239879: (19, {2: 1, 31: 1, 53: 1, 73: 1}),
 275131: (2, {2: 1, 3: 3, 5: 1, 1019: 1}),
 1824857: (3, {2: 3, 11: 1, 89: 1, 233: 1}),
 3462037: (2, {2: 2, 3: 1, 103: 1, 2801: 1}),
 9931121: (6, {2: 4, 5: 1, 124139: 1}),
 13446611: (2, {2: 1, 5: 1, 631: 1, 2131: 1}),
 34620371: (2, {2: 1, 5: 1, 3462037: 1}),
 88725409: (7, {2: 5, 3: 1, 37: 1, 24979: 1}),
 198673337: (3, {2: 3, 71: 1, 257: 1, 1361: 1}),
 688104449: (3, {2: 10, 367: 1, 1831: 1}),
 1258597741: (2, {2: 2, 3: 1, 5: 1, 139: 1, 229: 1, 659: 1}),
 11222870551: (7, {2: 1, 3: 1, 5: 2, 41: 1, 1824857: 1}),
 61485778897: (5, {2: 4, 3: 1, 37: 1, 34620371: 1}),
 78585990799: (3, {2: 1, 3: 1, 7: 1, 113: 1, 191: 1, 86693: 1}),
 1029569646037: (5, {2: 2, 3: 1, 967: 1, 88725409: 1}),
 11436354874843: (2, {2: 1, 3: 1, 31: 1, 61485778897: 1}),
 22810513753513: (5, {2: 3, 3: 2, 19: 1, 23: 1, 73: 1, 9931121: 1}),
 58451474096388211: (2, {2: 1, 3: 1, 5: 1, 24793: 1, 78585990799: 1}),
 1804399051972941313: (10, {2: 9, 3: 1, 7: 1, 163: 1, 1029569646037: 1}),
 4078709511709983667471: (6, {2: 1, 3: 5, 5: 1, 30707: 1, 275131: 1, 198673337: 1}),
 31634470972822633324905077: (2, {2: 2, 7: 1, 277: 1, 4078709511709983667471: 1}),
 377157431799070277228451763: (3,
                               {2: 1,
                                3: 1,
                                23: 1,
                                37: 1,
                                103: 1,
                                12269: 1,
                                58451474096388211: 1}),
 322933876590512543867881775719605749: (2,
                                        {2: 2,
                                         10639: 1,
                                         239879: 1,
                                         31634470972822633324905077: 1}),
 711981395908839004400956189539005523352571: (7,
                                              {2: 1,
                                               5: 1,
                                               47: 1,
                                               89: 1,
                                               719: 1,
                                               112163: 1,
                                               13446611: 1,
                                               688104449: 1,
                                               22810513753513: 1}),
 26871601844391401704100888505581146462372734683: (2,
                                                   {2: 1,
                                                    113: 1,
                                                    167: 1,
                                                    711981395908839004400956189539005523352571: 1})}


@cache
def verify_prime(p):
    if p == 2:
        return True
    generator, factors = PRIME_CERTIFICATES[p]
    assert all(2 <= q < p and e >= 1 and verify_prime(q) for q, e in factors.items())
    assert prod(q**e for q, e in factors.items()) == p - 1
    assert pow(generator, p - 1, p) == 1
    for q in factors:
        assert gcd(pow(generator, (p - 1) // q, p) - 1, p) == 1
    return True


def verify_sample(index, factors):
    k = 6 * index + 3
    numerator = 4105 * 17**k - 9 if k >= 0 else 4105 - 9 * 17**(-k)
    assert 16 * prod(factors) == abs(numerator)
    for p, order in factors.items():
        assert p not in (2, 3, 17) and verify_prime(p)
        assert order > 0 and (p - 1) % order == 0
        assert pow(17, 6 * order, p) == 1
        for q in PRIME_CERTIFICATES[p][1]:
            if order % q == 0:
                assert pow(17, 6 * (order // q), p) != 1


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    periods = {1}
    for index, factors in SAMPLES.items():
        verify_sample(index, factors)
        choices = {lcm(period, order) for period, order in product(periods, factors.values())}
        periods = {a for a in choices if not any(b < a and a % b == 0 for b in choices)}
    assert min(periods) == 10_979_362_245_930
    print(f'Least period permitted by the nine necessary tests: {min(periods):,}')
    print(f'Number of minimal divisibility alternatives: {len(periods)}')


if __name__ == '__main__':
    main()
