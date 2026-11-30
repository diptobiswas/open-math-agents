"""Search exact gain intervals along one directed path of prime shifted halves."""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import prod
from semiprime_support_census import prime, prime_power


def oddpart(n):
    return n // (n & -n)


def tail(floor):
    return F(4 * floor, 4 * floor - 3)


def exit_bound(min_u):
    # All same-core prices with u >= min_u multiply to at most 1+1/min_u.
    # Before c >= min_u there are at most this many 3-separated classes.
    c, count = 3, 0
    while c < min_u:
        count += 1
        c *= 3
    return (1 + F(1, min_u))**count * tail(min_u)


def prefixes(q, blocked):
    current, gain = q, F(1)
    used = {q}
    rows = []
    while (pp := prime_power(2 * current - 1)) is not None:
        p, e = pp
        if p in blocked or p in used or p <= 5:
            return
        gain *= F(2 * current, 2 * current - 1)
        rows.append((p, e, current))
        used.add(p)
        yield gain, frozenset(used), tuple(reversed(rows))
        current = p


def search(with_13, width, *, exhaustive=False):
    target = F(65, 64) if with_13 else F(35, 32)
    low = target * (1 - width)
    if low <= 1:
        raise ValueError('choose a narrower interval')
    block = {3, 5, 7}
    if with_13:
        block.add(13)
    # A path with no recipient q <= cutoff has all u=q-1 >= cutoff.
    cutoff = 16
    while exit_bound(cutoff) >= low:
        cutoff *= 2
    seen = set()
    hits = []
    depth = 0
    largest = 0

    def visit(q, gain, used, rows):
        nonlocal depth, largest
        if gain >= target:
            return
        if gain >= low:
            hits.append((gain, rows))
            return
        if rows in seen:
            return
        seen.add(rows)
        depth = max(depth, len(rows))
        largest = max(largest, q)
        e = 1
        while True:
            x = q**e
            r = (x + 1) // 2
            c = oddpart(r - 1)
            if gain * tail(c) < low:
                break
            if r not in used and r not in block and r > 5 and prime(r):
                visit(r, gain * F(x + 1, x), used | {r}, rows + ((q, e, r),))
                if hits and not exhaustive:
                    return
            e *= 2
    for q in range(7, cutoff + 1, 2):
        if q in block or not prime(q):
            continue
        for initial, used, rows in prefixes(q, block):
            visit(q, initial, used, rows)
            if hits and not exhaustive:
                break
        if hits and not exhaustive:
            break
    return cutoff, len(seen), depth, largest, hits


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('width', type=F)
    parser.add_argument('--all', action='store_true')
    args = parser.parse_args()
    for with_13 in (False, True):
        cutoff, total, depth, largest, hits = search(with_13, args.width, exhaustive=args.all)
        print('with 13', with_13, 'width', args.width, 'recipient cutoff', cutoff, 'visited', total,
              'depth', depth, 'largest recipient', largest, 'hits', len(hits))
        print('first hit', hits[:1])
