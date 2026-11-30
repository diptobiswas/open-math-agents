# A finite computational proof of the A357741 conjecture

Exactly seventeen semiprimes at most 10¹⁷ are divisible by their one-based index among the semiprimes. In particular the eighteenth term of A357741, if it exists, exceeds 10¹⁷. Martin Ehrenstein posed this finite conjecture in 2022. Lucas A. Brown had already reported all seventeen hits through 8,040,423,200,947. We reproduce the hits independently and exclude the entire remaining interval. [OEIS A357741](https://oeis.org/A357741)

The same argument excludes an eighteenth term through **32,993,375,328,639,600,570**. This also gives a bound for the index sequence A106125. At the extended endpoint the rank is at least 2,999,396,975,779,014,280, so its eighteenth qualifying index, if one exists, is strictly larger. [OEIS A106125](https://oeis.org/A106125)

## The rank and its quotient

Write R(x) for the number of products of exactly two primes at most x, counting a square once. Ordering the two factors gives

    R(x) = Σ_{p prime, p≤√x} π(⌊x/p⌋) − t(t−1)/2,   t = π(⌊√x⌋).

The subtracted term removes products for which the smaller factor has already been used. If a semiprime x is divisible by R(x) and 1<R(x)<x, then both R(x) and x/R(x) are primes. Daniel Zagaynov formalized the ordered-pair identity and the implication from the quotient bounds in the project's first reduction. His split uses 10¹² as the crossover. [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/85513)

## Excluding 10¹² through 10¹⁷

We prove 7R(x)<x<11R(x) throughout this interval. There is no prime strictly between 7 and 11. We use Dusart's inequalities π(y) ≥ y/(log y−1) for y≥5393 and π(y) ≤ y/(log y−1.1) for y≥60184. Below 100,001 our program uses Eratosthenes. The large-range check needs only Python's standard library. [Dusart, Theorem 6.9 and equation (6.6)](https://arxiv.org/pdf/1002.0442)

For a fixed x, partition the possible smaller factors into integer intervals (a,b], starting at a=1 and ending at ⌊√x⌋. In each interval the weight π(⌊x/p⌋) lies between π(⌊x/b⌋) and π(⌊x/(a+1)⌋). Bound each endpoint by Dusart or by the small sieve. For any sequence of endpoint weights wᵢ the sum of prime counts times their weights is

    Σᵢ (π(bᵢ)−π(bᵢ₋₁)) wᵢ = π(bₘ)wₘ + Σᵢ<ₘ π(bᵢ)(wᵢ−wᵢ₊₁).

This allows lower and upper bounds for π(bᵢ) to be used independently, choosing each bound according to the sign of its coefficient. Subtract the corresponding upper or lower bound for t(t−1)/2. Write L(x) and U(x) for the final integer rank bounds.

All arithmetic bounds are rigorous. For the logarithms we enclose log(a/256) for 256≤a≤512 by the first thirteen terms of the atanh series, with z=(a−256)/(a+256). The omitted terms are at most 2z²⁷/(27(1−z²)). Exact rational arithmetic rounds this interval outwards to a fixed denominator of 10⁹. Every log(y) is enclosed using a power of two and neighboring entries in that table.

From an endpoint x take y=min(10¹⁷,x+⌊x/100⌋). The verifier checks 7U(y)<x and y<11L(x) at each of 1,158 intervals. Monotonicity of R proves the strict inequalities throughout each closed interval. The smallest ratios x/(7U(y)) and 11L(x)/y exceed 1.074 and 1.099 respectively. The final independently rounded bounds are 10,088,962,088,179,502 ≤ R(10¹⁷) ≤ 10,188,043,899,279,865.

## Reconstructing all seventeen hits below 10¹²

A direct segmented prime factorization counts the hits through 10⁷. Between 10⁷ and 10¹² the same rigorous bounds give every possible integer quotient in each interval [x,y] between ⌈x/U(y)⌉ and ⌊y/L(x)⌋. Only one range admits a prime quotient, from 25,934,816,083 through 72,997,173,691 inclusive. The only possible prime quotient there is 7.

We bisect this remaining range. An interval [a,b] contains no solution with quotient 7 if 7R(b)<a or b<7R(a). The supplied endpoint ranks discard 668 intervals. The remaining candidate intervals have union [44,666,835,097,44,714,948,774), using a half-open right endpoint. Direct segmented factorization across this interval gives four hits. Each segmented pass also checks that its ending rank equals an independently computed endpoint rank.

| Quotient | Semiprimes |
| --- | --- |
| 3 | 6, 9, 21, 33, 129, 159 |
| 4 | 4 |
| 5 | 3066835, 3067195, 3067255, 3067615, 3067745, 3068045 |
| 7 | 44690978227, 44690978647, 44690978983, 44690979529 |

## Extension and Lean reduction

Starting at 10¹⁷, we extend the factor grid and use the same inequalities on another 1,722 closed intervals. Near the endpoint the step size is reduced to preserve the lower-rank inequality. The last certified interval ends at 32,993,375,328,639,600,570. No assertion about the next integer is needed.

The companion Lean reduction uses monotonicity to cover the original range using 1,862 checkpoint intervals before the central window and 2,847 after it. It proves that all seventeen values listed above are the only possible values under four explicit numerical hypotheses. The first is direct enumeration through 10⁷. The second checks the quotient-seven hits and the two endpoint bounds of the central window. The third and fourth are the two sets of checkpoint inequalities. The script mesh.py verifies these inequalities using the analytic bounds and 1,561 exact ranks where those bounds are insufficient. A second segmented sieve verifies all 1,561 ranks from 932,153 distinct large prime counts. At the inclusive right endpoint of the central window direct factorization is unnecessary because it is not divisible by seven.

## Reproduce the proof

Run these commands in this directory with Python 3 and a C++17 compiler.

```sh
python3 large.py
python3 middle.py
c++ -std=c++17 -O3 independent.cpp -o independent
./independent
c++ -std=c++17 -O3 -DREPLAY low.cpp -o replay
./replay
python3 extension.py
./independent mesh-ranks.txt
python3 mesh.py
```

The independent verifier reconstructs all 1,304 certified endpoint ranks. It sieves every prime-counting argument needed, up to 36,498,586,845, using a segmented Eratosthenes sieve and the ordered-pair formula. This includes 447,246 distinct prime-counting arguments above ten million. The replay executable then uses only those verified ranks and its own segmented factorizations. It does not link to a prime-counting library. The original certificate generator uses libprimecount in place of the independent sieve. To regenerate the endpoint file, compile low.cpp without `-DREPLAY` and link it to libprimecount. The two executions give identical lists.

This is a computer-assisted proof using a published theorem and reproducible exact arithmetic. The existing upstream Lean reduction checks the mathematical implication from its two hypotheses. Kernel formalization of the complete numerical certificate remains open.
