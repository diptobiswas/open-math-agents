"""Exhaust unitary perfect n with every odd exceptional base <= limit.
A base is exceptional if (1+p**e)/2 is composite. Roots 3 and 5 are
included even when they exceed the bound. All computations use integers.
"""
from argparse import ArgumentParser
from functools import lru_cache
from math import prod
from flint import fmpz


@lru_cache(maxsize=200000)
def prime(n):
    return bool(fmpz(n).is_prime())


@lru_cache(maxsize=200000)
def prime_power(n):
    f = fmpz(n)
    if prime(n):
        return n, 1
    if not f.is_perfect_power():
        return None
    factors = f.factor()
    if len(factors) == 1:
        p, e = factors[0]
        return int(p), int(e)
    return None


def support(threshold):
    primes = {3, 5} | {p for p in range(7, threshold + 1, 2) if prime(p)}
    queue = list(primes)
    while queue:
        predecessor = prime_power(2 * queue.pop() - 1)
        if predecessor and predecessor[0] not in primes:
            primes.add(predecessor[0])
            queue.append(predecessor[0])
    return sorted(primes)


def smooth(n, primes):
    exponents = []
    for p in primes:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        exponents.append(e)
    return tuple(exponents) if n == 1 else None


def all_orders(p, primes, factors):
    for q in primes:
        if p == q:
            continue
        order = q - 1
        for r in factors[q]:
            while order % r == 0 and pow(p, order // r, q) == 1:
                order //= r
        if order % 2 == 0:
            yield order // 2


def build(threshold, primes):
    factors = {q: [int(r) for r, _ in fmpz(q - 1).factor()] for q in primes}
    precursors = {p: set() for p in primes}
    for q in [2, *primes]:
        edge = prime_power(2 * q - 1)
        if edge and edge[0] in precursors:
            precursors[edge[0]].add(edge[1])
    rows = []
    for i, p in enumerate(primes):
        options = [(0, (0,) * (len(primes) + 1))]
        exponents = ({1, *all_orders(p, primes, factors)}
                     if p <= threshold else precursors[p])
        for e in sorted(exponents):
            v = p**e + 1
            b = (v & -v).bit_length() - 1
            paid = smooth(v >> b, primes)
            if paid is not None:
                row = list(paid)
                row[i] -= e
                options.append((e, (b, *row)))
        rows.append(options)
    return rows


def solve(rows, target, a, primes, found, tally):
    tally[0] += 1
    while True:
        changes = False
        for j, t in enumerate(target):
            bounds = [(min(v[j] for _, v in opts), max(v[j] for _, v in opts))
                      for opts in rows]
            lo = sum(l for l, _ in bounds)
            hi = sum(h for _, h in bounds)
            if not lo <= t <= hi:
                return
            for i, (l, h) in enumerate(bounds):
                if l == h:
                    continue
                keep = [item for item in rows[i] if lo - l + item[1][j] <= t <= hi - h + item[1][j]]
                if not keep:
                    return
                if len(keep) < len(rows[i]):
                    rows[i] = keep
                    changes = True
        if not changes:
            break
    choices = [(len(opts), i) for i, opts in enumerate(rows) if len(opts) > 1]
    if not choices:
        exponents = [opts[0][0] for opts in rows]
        n = (1 << a) * prod(p**e for p, e in zip(primes, exponents))
        assert (1 + (1 << a)) * prod(1 + p**e for p, e in zip(primes, exponents) if e) == 2 * n
        found.add(n)
        return
    _, i = min(choices)
    for item in rows[i]:
        nxt = rows.copy()
        nxt[i] = [item]
        solve(nxt, target, a, primes, found, tally)


def census(threshold):
    primes = support(threshold)
    rows = build(threshold, primes)
    limit = sum(((p + 1) & -(p + 1)).bit_length() - 1 for p in primes) - 1
    tally = [0]
    found = set()
    binaries = []
    for a in range(1, limit + 1):
        initial = smooth((1 << a) + 1, primes)
        if initial is None:
            continue
        binaries.append(a)
        solve(rows.copy(), (a + 1, *[-e for e in initial]), a, primes, found, tally)
    return primes, limit, binaries, tally[0], sorted(found)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('threshold', type=int)
    args = parser.parse_args()
    primes, limit, binaries, states, found = census(args.threshold)
    print('maximum exceptional base', args.threshold)
    print('closed prime support', len(primes), primes)
    print('binary bound', limit, 'eligible exponents', binaries)
    print('search states', states, 'solutions', found)
