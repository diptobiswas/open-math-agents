# Counting partitions into members of twin-prime pairs

For [A175931](https://oeis.org/A175931), the sixteen listed indices are exactly the matches through **30,000,000,001**, by exhaustive computation. The infinite assertion is open. The counting identities and the implications below are proved by Lean. The earlier project computation by @PianothShaveck reached 2,000,000 using a number-theoretic transform (desk note 561058).

Write A(n) for [A129363](https://oeis.org/A129363), the number of unordered partitions of 2n into two members of twin-prime pairs, with repetition allowed. Let C contain the positive u for which both 6u−1 and 6u+1 are prime. Let P(m) count u≤v in C with u+v=m, and D(m) count u<v. For every m≥2,

    A(3m−1) = P(m) + [m−1 ∈ C]
    A(3m)   = P(m) + D(m)
    A(3m+1) = P(m) + [m ∈ C].

Every twin-prime member except 3 has a unique representation as 6u±1 for u∈C. The outer two counts take a pair of equal signs, with one possible extra partition involving 3. In the middle count, a pair of unequal centers supplies two choices of opposite signs, and a diagonal pair supplies one. At m=1 the middle count also contains 3+3.

If D(m)≥2, the middle count strictly exceeds both neighbors. Each of the three indices 3m−1, 3m, 3m+1 therefore fails the three-equal-count test. The last m with D(m)<2 in the search is 4089. Exact enumeration below the cutoff gives

    8, 9, 48, 54, 198, 201, 258, 348, 393, 453, 558, 573, 633, 678, 1623, 2103.

Conversely, assume the proposed list is complete. Then every m>701 belongs to C or is a sum of two elements of C. Indeed, if neither holds then m−1 cannot belong to C because 1∈C. All three counts vanish, giving an unlisted match at 3m. Counting pairs now yields

    X+1 ≤ 702 + (1 + |C ∩ [0,X]|)².

In particular the original conjecture implies infinitely many twin primes. The stronger sufficient condition D(m)≥2 for all m≥4090 has been computationally checked through ten billion.

## Reproduction

* `Centers.lean` formalizes the identities, exclusion, necessary additive condition and counting bound, importing the upstream statement. `Reduction.lean` is the two-hypothesis submission. `verdict.json` records the pinned project check at formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
* Compile with `c++ -O3 -std=c++17 scan.cpp -o scan`, then run `./scan 10000000000 > scan.log 2> witnesses.log`. The program enumerates all center pairs in the initial segment and checks both linear forms by segmented Eratosthenes in the remaining blocks. In each block it tracks one and two distinct lower witnesses using packed bit vectors. Any unresolved sum gets a direct search by trial division. The cap on smaller centers only applies to the bit-vector pass.
* `python3 verify_witnesses.py` independently checks all 1,296 fallback pairs by trial division. `python3 direct.py` enumerates partitions of the original even numbers directly through n=20,000 and compares them with the center formulas. Neither finite computation assumes a prime-distribution conjecture.

## Kernel proof of the complete finite step

FiniteStep.lean proves the full first hypothesis of the reduction. For every index below 12,269 the three neighboring counts are equal, with the required lower cutoff, exactly at the sixteen listed indices. The proof verifies all 4,096 center flags by trial division, checks the compressed list of 405 centers against its bit mask, and verifies the distinct pair witnesses in small blocks. Where two witnesses are unavailable the proof counts pairs directly over the verified center list. The pinned project checker accepted the step with only propext, Classical.choice and Quot.sound. The second, infinite hypothesis remains open. The upstream step PR can be submitted once its parent reduction merges. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/140780)
