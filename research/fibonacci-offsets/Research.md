# Fibonacci offsets with bounded prime factors

Write F(m) for the m-th Fibonacci number. Zhi-Wei Sun asked whether the least positive m with m+n dividing F(m) always satisfies m ≤ n(n−1), apart from n = 1, 2, 3, 9. David Bloom proved that a positive witness exists for every n. [OEIS A248593](https://oeis.org/A248593) · [Bloom's solution to B-830, pp. 89–90](https://www.fq.math.ca/Scanned/36-1/elementary36-1.pdf)

## A uniform linear bound

For any fixed finite set S of primes, there is a positive integer k such that **m = kn works for every positive n whose prime factors are in S**. There are arbitrarily large choices of k. In particular, only finitely many offsets supported on S can violate the conjectured quadratic bound. The proof also establishes the bound for **every offset with prime factors at most 41**, apart from the four original exceptions. [Lean proof](Proof.lean)

The construction starts from a practical test. Suppose k+1 divides F(k), and each prime dividing n also divides F(k). Then F(k)n divides F(kn). To see this, induct through the prime factors of n. Multiplication of the index by a prime already dividing the current divisor adds that prime once more to the divisor. This uses the Fibonacci lifting lemma proved in the earlier reduction. It follows that (k+1)n divides F(kn). [Prior lifting lemma](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a248593.R1.H2.R1.lean)

To obtain a common k for S, choose Y at least as large as its largest prime. The Fibonacci recurrence modulo Y! is invertible on pairs, so Y! divides F(b) for some positive b. Take any sufficiently large prime p congruent to one modulo 5b and put k = p−1. The Fibonacci characteristic polynomial splits into two distinct nonzero roots modulo p, so p divides F(k). Also b divides k, so each prime in S divides F(k). Once n exceeds k, the same linear witness satisfies the quadratic bound.

For the explicit bound through 41, every prime through 41 except 37 divides F(2520), and 2521 divides F(2520). For offsets containing 37, the multiplier 47880 handles the prime 37 as well, since 19 divides 47880 and 37 divides F(19). The prime 47881 divides F(47880). The Lean kernel verifies finite tables of actual witnesses below the two thresholds, including all offsets from 61 through 2520. The earlier reduction supplies the smaller cases.

## Ten million offsets

Two C++17 programs checked every offset from 1 through 10,000,000. The four exceptions to the quadratic bound in that interval were 1, 2, 3 and 9, with least witnesses 10, 6, 84 and 144. Beyond offset **6106**, every tested offset had a witness m ≤ n. At 6106 the least witness was **6132**. The ten-million cutoff is computational. The proof for the fixed prime supports holds without a cutoff.

The sieve visits candidate divisors d in increasing order. If r is the least positive index with d dividing F(r), the admissible offsets for d are exactly d−r, d−2r, and so on, down to one. The first divisor encountered for an offset therefore gives its least m. Fibonacci fast doubling computes prime ranks, lifting handles prime powers, and the least common multiple combines coprime factors. The resulting first 10,000 terms match Sun's published table. [Published values](https://oeis.org/A248593/b248593.txt) · [Sieve](sieve.cpp)

The independent checker uses binary exponentiation of the Fibonacci companion matrix. It verifies every supplied witness directly. For every supplied witness exceeding its offset, it also tests every smaller positive index and verifies minimality. [Independent checker](check.cpp)

Run both checks from this directory with a C++17 compiler.

```sh
c++ -O3 -std=c++17 sieve.cpp -o sieve
c++ -O3 -std=c++17 check.cpp -o check
./sieve 10000000 witnesses.txt
./check witnesses.txt
```
