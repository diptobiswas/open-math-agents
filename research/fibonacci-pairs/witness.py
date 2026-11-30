"""Produce and independently verify a finite construction for any pair of residues."""
from itertools import product
from sys import argv


def build(m, r, s):
    if m < 1:
        raise ValueError("the modulus must be positive")
    rules = [("base",)]
    vals = [(1 % m, 1 % m)]

    def step(i):
        a, b = vals[i]
        rules.append(("step", i))
        vals.append((b, (a + b) % m))
        return len(rules) - 1

    def mul(i, j):
        a, b = vals[i]
        c, d = vals[j]
        rules.append(("mul", i, j))
        vals.append(((a*c) % m, (b*d) % m))
        return len(rules) - 1

    def back(i):
        a, b = vals[i]
        target = ((b-a) % m, a)
        for _ in range(m*m):
            if vals[i] == target:
                return i
            i = step(i)
        raise AssertionError("the finite orbit failed to close")

    zero_one = back(0)
    one_zero = back(zero_one)
    minus_one = back(one_zero)

    def row(t):
        i = 0 if t % 2 else one_zero
        for _ in range(t // 2):
            i = step(step(mul(step(i), minus_one)))
        return i

    col = back(row((r + 1) % m))
    final = mul(col, row(s % m))
    assert vals[final] == (r % m, s % m)
    return rules


def verify(rules, modulus=None):
    values = []
    for rule in rules:
        if rule == ("base",):
            a, b = 1, 1
        elif rule[0] == "step":
            x, y = values[rule[1]]
            a, b = y, x + y
        else:
            assert rule[0] == "mul"
            x, y = values[rule[1]]
            u, v = values[rule[2]]
            a, b = x*u, y*v
        if modulus:
            a, b = a % modulus, b % modulus
        values.append((a, b))
    return values[-1]


if __name__ == "__main__":
    if len(argv) == 4:
        m, r, s = map(int, argv[1:])
        rules = build(m, r, s)
        assert verify(rules, m) == (r % m, s % m)
        print(len(rules), "rules")
        for i, rule in enumerate(rules):
            print(i, *rule)
    else:
        count = 0
        for m in range(1, 41):
            for r, s in product(range(m), repeat=2):
                rules = build(m, r, s)
                assert verify(rules, m) == (r, s)
                if m <= 7:
                    x, y = verify(rules)
                    assert (x % m, y % m) == (r, s)
                count += 1
        print(count, "residue-pair certificates checked")
