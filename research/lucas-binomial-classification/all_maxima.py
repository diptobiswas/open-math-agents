"""Cross-check Caveney's proposed suffix language against the exact central ratios."""
from math import comb, isqrt

limit = 1_000_000
lucas = [2, 1]
while lucas[-1] <= limit:
    lucas.append(sum(lucas[-2:]))


def representations(i, n, mask):
    if n > limit:
        return
    if i == len(lucas):
        yield n, mask
        return
    yield from representations(i + 1, n, mask)
    if (i == 0 or not mask & (1 << (i - 1))) and (i != 2 or not mask & 1):
        yield from representations(i + 1, n + lucas[i], mask | (1 << i))


def suffix(mask):
    if mask & 1:
        return True
    while mask & 15 == 2:
        mask >>= 4
    return mask & 15 == 10


def nonsquare_by_ratio(n):
    d = isqrt((n + 1) ** 2 // 5)
    return (n - d) % 2 == 1 and (n + 1) ** 2 < 4 * (d + 1) ** 2 + d * d


seen = bytearray(limit + 1)
exceptions = []
true_count = 0
for n, mask in representations(0, 0, 0):
    assert not seen[n]
    seen[n] = 1
    positive = suffix(mask)
    assert nonsquare_by_ratio(n) == positive, (n, mask)
    true_count += positive
    if n <= 150:
        maximum = max(comb(i, j) * comb(n - j, n - i)
                      for i in range(n + 1) for j in range(i + 1))
        assert (isqrt(maximum) ** 2 != maximum) == positive, n
    if positive and not (mask & 1 or mask & 15 == 10) and n < 200:
        exceptions.append(n)
assert all(seen)
print(f"{limit + 1} distinct inputs tested, {true_count} nonsquare maxima")
print("First extra members below 200:", sorted(exceptions))
