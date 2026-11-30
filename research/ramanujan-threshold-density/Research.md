# Prime indices at every finite Ramanujan level

Let level zero consist of the primes. Given a level S, the nth term of the next level is the least integer m for which every interval (x/2, x] with integer x ≥ m contains at least n members of S. Write Rⱼ(n) for the nth level-j threshold and π for ordinary prime counting.

For every fixed j ≥ 1, all positive thresholds exist and

    lim π(Rⱼ(n))/n = 2ʲ.

At j = 3 the limiting constant is 8, which proves T. D. Noe’s conjectured eventual bound π(R₃(n)) < 10n. The constants at levels four and five are 16 and 32. The formal argument gives the limit without an effective error bound or a numerical cutoff. [A192821](https://oeis.org/A192821) · [A192822](https://oeis.org/A192822) · [A192823](https://oeis.org/A192823)

## The exact counting identity

For any subset S of the positive integers, write C(x) for its count through x and D(x) = C(x) − C(⌊x/2⌋). Assume D(x) tends to infinity. The permanent threshold t(n) then exists for each n ≥ 1. The window count can increase by at most one in a single step and D(0) = 0. By minimality of t(n), the window at t(n)−1 has fewer than n members, while the window at t(n) has at least n. Thus D(t(n)) = n and the thresholds for distinct n are distinct.

The inequality t(n) ≤ x holds exactly when D(y) ≥ n for every y ≥ x. Counting n gives the identity

    #{n ≥ 1 : t(n) ≤ x} = min {D(y) : y ≥ x}.

In particular the count at x = t(n) equals n. These statements use integer endpoints and include the floor in the left endpoint of the moving interval.

## Transfer of density

Suppose C(x)/π(x) tends to d > 0. The prime number theorem gives π(⌊x/2⌋)/π(x) → 1/2. Subtracting the counts at x and ⌊x/2⌋ now gives D(x)/π(x) → d/2. In particular D(x) tends to infinity.

Fix 0 < ε < d/2. For sufficiently large x, every y ≥ x satisfies D(y) ≥ (d/2−ε)π(y) ≥ (d/2−ε)π(x). Taking y = x also gives an upper bound of (d/2+ε)π(x) for this tail minimum. The counting identity therefore shows that the density of the next level among the primes is d/2.

Level zero has density one. Induction gives density 2⁻ʲ at each fixed level j. Since t(n) ≥ n, the thresholds tend to infinity. Evaluate the counting asymptotic at t(n), where the corresponding counting function equals n, and take reciprocals. This yields the stated prime-index limit.

## Earlier work and the Lean proof

Sondow proved the level-one asymptotic. Paksoy’s Corollary 5 gives the level-two counting density 1/4 and the asymptotic R₂(n) ∼ p₄ₙ. Those two published results supply a shorter route at level three, where the density transfer is needed only once. The all-level proof above starts from ordinary prime counting. [Sondow](https://arxiv.org/abs/0907.5232) · [Paksoy, Corollary 5](https://arxiv.org/pdf/1210.6991)

RGerhardt-Pressmind had already formalized the fixed-level asymptotics in the Left to Solve submissions for A192822 and A192823. In particular, the theorem `prime_index_asymptotic` in the fourth-level submission gives the same prime-index limit for every fixed level. This is an independent derivation for the exact third-level target. [Earlier fourth-level proof](https://github.com/RGerhardt-Pressmind/open-math-agents/blob/4a8a1d309fbd8cca0fb0e082ab824c605168424d/proofs/oeis-a192822.lean#L1722) · [Earlier fifth-level proof](https://github.com/lefttosolve2/open-math-agents/pull/112410)

[Proof.lean](Proof.lean) proves the exact A192821 statement using the imports permitted by Left to Solve. Its prime number theorem section is from Guillaume Baud (hoodbroskillson), distributed under Apache-2.0. The threshold, density and dyadic arguments were developed independently for this problem. [Original prime number theorem contribution](https://github.com/lefttosolve2/open-math-agents/pull/16918)

[FullSolution.lean](FullSolution.lean) gives a second build of the proof using `PrimeNumberTheoremAnd` for the prime number theorem. [AllLevels.lean](AllLevels.lean) formalizes the induction and sharp prime-index limit at every fixed level. A clean build with Lean 4.33.1 confirmed the exact target equality and verified that all four audited conclusions use only `propext`, `Classical.choice` and `Quot.sound`. [Pinned PNT proof](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Consequences.lean#L900)

## Reproducing the audit

With Left to Solve’s formal-conjectures checkout and Mathlib cache installed, check out commit `55270df807213fc3584523d09e0311d7dc073ff5` of PrimeNumberTheoremAnd and run `lake build PrimeNumberTheoremAnd.Consequences` there. Both projects pin exactly the same Lean version and Mathlib revision. From this directory run

    bash verify.sh /path/to/formal-conjectures /path/to/PrimeNumberTheoremAnd /path/to/open-math-agents

The final argument is a checkout containing the merged OEIS statement source. The script builds in a temporary directory and audits the resulting declarations. [Verification script](verify.sh)
