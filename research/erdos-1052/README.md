# Exceptional primes in unitary perfect numbers

For a positive integer n, let σ*(n) be the sum of all divisors d with gcd(d,n/d)=1. A unitary perfect number satisfies σ*(n)=2n. For each prime p dividing n, let e be its exact exponent. Call p **exceptional** when p>5 and (pᵉ+1)/2 is composite.

| Hypothesis | Result | Verification |
| --- | --- | --- |
| At most two exceptional primes | Exactly 6, 60, 90 and 87360 | Pinned Lean kernel, both implications |
| At most four exceptional primes | Exactly the same four numbers | Exact integer and rational search with kernel-checked structural inputs |
| All but one exceptional prime are at most 31 | Exactly the same four numbers | Exact search with no bound on the remaining prime |
| Three does not divide n | At least 1,001 exceptional primes | 22 exact integer bounds |

Wall’s number 146361946186458562560000 has five exceptional primes, namely 7, 11, 19, 79 and 109. These classifications leave the unrestricted finiteness question in Erdős problem 1052 open. [Problem and references](https://www.erdosproblems.com/1052)

## Why a bound on exceptions helps

At each nonexceptional p>5 the number q=(pᵉ+1)/2 is a prime divisor of n. Each q can have at most one such predecessor, because 2q−1 is a power of a single prime. These arrows have no cycles and form disjoint paths ending in exceptional primes. Along a path, the odd part of q−1 is a multiple of the odd part of p−1. Each strict increase is by a factor of at least three. This gives a uniform upper bound on the gain contributed by all sufficiently large prime factors along a bounded number of paths.

The proof through two exceptions combines these path bounds with a finite table of small predecessors. In the three- and four-exception cases the arithmetic replay bounds the contribution of the unenumerated tails with rational inequalities. The search through four exceptions finishes by checking three residual configurations. In the three-free case both the number of path starts and the number of path ends restrict which prime powers can occur together. Each of the 22 cases gives an upper bound for the logarithm of the unitary divisor ratio strictly below log 2. [Final Lean theorem](lean/CofactorTwoExceptionalShifts.lean) · [Four-exception replay output](audits/four-exceptional-exact.txt) · [Three-free prices](arithmetic/three-free-prices-1000.json)

## Reproduce the checks

The Lean proof uses Lean 4.33.1, formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and the merged OMA reductions at commit `088c0aacb2f778d8dad319f454b785e4f8222106`. The helper modules are included as readable source. The replay gets the imported OMA reductions from this repository’s Git history and builds them in a temporary directory. Run the following in this directory with the pinned formal-conjectures checkout and its Mathlib cache available.

```sh
python3 verify_lean.py /path/to/formal-conjectures
```

For the arithmetic replay, use a Python environment with `python-flint==0.9.0`. Run the commands with assertions enabled. The interval estimates and final comparisons use exact integers and fractions. The three-free verification reads the supplied integer prices and does not run the optimizer.

```sh
cd arithmetic
python small_binary.py
python semiprime_support_census.py 1000
python three_exceptional_exact.py
python four_exceptional_exact.py
python second_exceptional_frontier.py 31 8
python three_free_joint_certificate.py 1000
```

The final four-prime replay prints the four solutions. The second-largest-prime calculation reports 843 path systems and zero open cases. The three-free replay compares its worst bound 6926000737 to a strict lower bound of 6931471800 for 10¹⁰ log 2. The kernel audit for the two-exception theorem lists only propositional extensionality, classical choice and quotient soundness. [Kernel output](audits/CofactorTwoExceptionalShifts.txt) · [Second-largest-prime replay output](audits/second-frontier-31-binary.txt) · [Three-free replay output](audits/three-free-replay-1000.txt)
