"""Check the maximizer prediction both by exhaustive search and by exact ratios."""
from math import comb, isqrt

LIMIT = 100_000
lucas, fib = [2, 1], [0, 1]
while lucas[-1] <= LIMIT:
    lucas.append(lucas[-1] + lucas[-2])
    fib.append(fib[-1] + fib[-2])


def representations(i, n, digits):
    if n > LIMIT:
        return
    if i == len(lucas):
        yield n, digits
        return
    yield from representations(i + 1, n, digits)
    if i - 1 not in digits and (i != 2 or 0 not in digits):
        yield from representations(i + 1, n + lucas[i], digits | {i})


def central(n, d):
    a = (n - d) // 2
    b = n - d - a
    return comb(a + d, d) * comb(b + d, d)


all_max = {
    n: max(comb(i, j) * comb(n - j, n - i)
           for i in range(n + 1) for j in range(i + 1))
    for n in range(1, 151)
}
checked = small = 0
for n, digits in representations(0, 0, set()):
    one = 0 in digits
    if not (one or (1 in digits and 3 in digits)):
        continue
    d = sum(fib[i] for i in digits) + (1 if one else -1)
    r = (n + 1 - d) // 2
    assert n == d + 2 * r - 1 and d * d < r * (r + d) < (d + 1) ** 2
    checked += 1
    if n in all_max:
        answer = all_max[n]
        assert central(n, d) == answer and isqrt(answer) ** 2 != answer
        small += 1
print(f"{checked} Lucas-odd integers checked through {LIMIT}")
print(f"{small} direct comparisons with the defining maximum through 150")
