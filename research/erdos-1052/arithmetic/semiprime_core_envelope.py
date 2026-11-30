"""Rational upper bounds on the gain from prime shifted halves at bases > 5."""
from argparse import ArgumentParser
from fractions import Fraction
from math import prod
from semiprime_support_census import prime, prime_power


def core_price(c, last):
    gain = Fraction(1)
    for j in range(1, last + 1):
        q = (c << j) + 1
        if prime(q):
            x = 2 * q - 1
            pp = prime_power(x)
            if pp and pp[0] > 5:
                gain *= Fraction(x + 1, x)
    return gain * (1 + Fraction(1, c << (last + 1)))


def bounds(k, layers, max_shift):
    start = 3
    envelope = Fraction(1)
    winners = []
    for _ in range(layers):
        options = [(core_price(c, max_shift), c) for c in range(start, 3*start, 6)]
        selected = sorted(options, reverse=True)[:k]
        envelope *= prod(price for price, _ in selected)
        winners.append([c for _, c in selected])
        start *= 3
    debt = Fraction(3*k, 4*start)
    if debt >= 1:
        raise ValueError('more layers required for a finite tail price')
    return envelope / (1 - debt), winners


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int)
    parser.add_argument('--layers', type=int, default=6)
    parser.add_argument('--max-shift', type=int, default=12)
    args = parser.parse_args()
    bound, chosen = bounds(args.k, args.layers, args.max_shift)
    scaled = (bound.numerator * 1_000_000 + bound.denominator - 1) // bound.denominator
    print('exception count', args.k, 'layers', args.layers, 'last shift', args.max_shift)
    print('good gain at most', scaled, '/ 1000000', 'largest entries by triple interval', chosen)
