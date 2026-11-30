# Complementary divisor sums and the fifth term of A128276

Kok Seng Chua asks for the least product of five odd primes for which every pair of complementary divisors of twice that product has prime sum. No such product exists through **1,000,000,000,000**. The exhaustive search below covers 30,540,062,969 distinct products. Over the original range through 2,000,000,000, every product of five distinct odd primes has a complementary divisor sum divisible by a prime at most **229**. The constant is attained. An independent segmented integer sieve confirms the exclusion through the same trillion bound.

Assuming Dickson's prime tuple conjecture, **every even squarefree positive integer** N admits arbitrarily large primes q such that every complementary divisor sum of Nq is prime. This proves the conditional existence of every term of A128276. The accompanying Lean file proves this theorem for arbitrary N and verifies the reduction of the registered statement to two explicit finite searches. The numerical searches are provided in C++.

## Why every even squarefree base extends

Take all the linear forms q and dq + e for the ordered factorizations de = N. Fix a prime p. If p divides N, its valuation is exactly one. At q = 1, exactly one of d and e is divisible by p, so every d + e is nonzero modulo p.

Otherwise p is odd. Take a nonsquare z in the finite field of order p, and choose q = −z/N in that field. This q is nonzero. If dq + e vanished, multiplication by e would give e² = −Nq = z. This contradicts the choice of z. The linear forms therefore have no fixed prime divisor.

Dickson's conjecture supplies arbitrarily large prime values q for which all the forms are prime. Choose q > N. In each factorization uv = Nq the prime q divides one of u,v. Removing it gives a factorization of N, so the sum u + v is one of the forms. Starting with N = 2, append a new odd prime at each step. Squarefreeness is preserved and the number of odd prime factors increases by one.

Chua credits the conditional existence claim to Carl Pomerance. Tony Noe exhibited the 33 linear forms for N = 2310. Emmanuel Vantieghem reported an exhaustive lower bound of 10¹¹ in the doubled variable, corresponding to 5 × 10¹⁰ in the variable used here. [OEIS A128276](https://oeis.org/A128276) · [Prime Puzzle 549](https://primepuzzles.net/puzzles/puzz_549.htm).

## The exhaustive search

If a prime p occurs twice in m, both p and 2m/p are divisible by p, and their sum exceeds p. It suffices to consider squarefree products. Enumerate the four smallest odd primes in increasing order. Write b for their product and let q range over primes larger than the fourth and at most the search bound divided by b. At each recursion level the product of the smallest possible remaining primes is a lower bound for all extensions. A sieve of Eratosthenes supplies the individual primes. These loops visit every eligible product exactly once.

For each divisor d of 2b use the sum dq + 2b/d. The 32 divisors produce all 32 complementary pairs. A prime p from 3 through 73 that does not divide 2b excludes the residue q = −2b/d² modulo p. Each sum exceeds 73 because its square is at least 8m and m is at least 15,015. After this exact filter the program checks the remaining sums by strong probable-prime tests at bases 2, 3, 5, 7, 11, 13 and 17. Every rejection furnishes a compositeness witness. Since no tuple passed, the exclusion does not depend on a bound for strong pseudoprimes.

| Bound on m | Four-prime bases | Five-prime products | Survived the small-prime filter | All sums prime |
| ---: | ---: | ---: | ---: | ---: |
| 2,000,000,000 | 147,971 | 35,948,599 | 2,534 | 0 |
| 100,000,000,000 | 2,911,207 | 2,607,940,246 | 158,144 | 0 |
| 1,000,000,000,000 | 16,118,554 | 30,540,062,969 | 1,744,088 | 0 |

For each of the 2,534 survivors at the original bound, trial division gives a proper prime divisor at most 229 for at least one sum. In the hardest case m = 1,448,779,515 = 3 × 5 × 59 × 157 × 10427, none of its 32 sums is divisible by a prime less than 229. One pair is 615193 × 4710 = 2m, with sum 619903 = 229 × 2707. The last equality and the minimum over all 32 pairs can be checked directly by the short Python verifier.

The second program enumerates **odd integers** in segments and sieves the two necessary primes m + 2 and 2m + 1. Through two billion, 12,354,368 integers survive. Direct trial division leaves 771,864 products of five distinct odd primes. The independent program checks the odd divisor of each complementary pair by trial division and finds zero successes. At 100,000,000,000 the same independent program finds 436,224,991 integers passing the two-prime filter and 35,199,059 remaining five-prime products. Again none passes every divisor-pair test. Through one trillion, the [independent run](independent-1t.log) found 3,645,704,872 integers with both necessary primes, then 327,480,063 products of five distinct odd primes. Zero passed all the remaining tests. The [first algorithm](search-1t.log) enumerates the five-prime products before filtering.

## Reproduce

Run the following in this directory with a C++17 compiler and Python 3. The optional third argument to the first executable exports one exact factorization for each survivor at the original bound.

```sh
c++ -O3 -std=c++17 search.cpp -o search
./search 2000000000 cert-local.txt
cmp cert-local.txt cert.txt
./search 100000000000
./search 1000000000000
c++ -O3 -std=c++17 independent.cpp -o independent
./independent 2000000000
./independent 100000000000
./independent 1000000000000
python3 verify_witnesses.py
```

The [complete certificate](PrefixCertificate.md) discharges both parts of the registered theorem. The pinned Lean checker verifies the bound of two billion. The two independent integer programs establish the separate computational bound of one trillion. The exact fifth term remains unknown.
