# A strict lower-density bound for integers with an even prime count

Let E(X) count the positive integers m < X with π(m) even. There is a constant η > 0 such that E(X) ≥ (1/64 + η)X for all sufficiently large X. In particular, the nth positive integer a(n) with even prime count satisfies a(n) < 64n eventually. This gives the additive error tending to zero requested in the registered statement of A057811. The same counting argument applies to odd prime counts.

Chung and Li proved that the lower density is at least 1/64. That endpoint alone allows a(n) to exceed 64n by an unbounded sublinear amount. The argument below combines their upper bound on close prime pairs with Mastrostefano’s unconditional theorem on short intervals containing three primes. [Chung and Li, Lemma 3.1 and Theorem 1.1](https://math.colgate.edu/~integers/n79/n79.pdf) · [Mastrostefano, Theorem 1.1](https://arxiv.org/abs/1812.11784)

## A finite inequality

Fix a positive integer X. Set h = ⌊log(X)/16⌋, using the natural logarithm. For 0 ≤ m < X, let Iₘ be the h consecutive integers ending at m, restricted to nonnegative integers. Let kₘ be its prime count, and let uₘ be the number of those primes having an even index in the increasing sequence 2, 3, 5, …, indexed from one. Define three sums over these endpoints.

- M is the sum of uₘ.
- W is the sum of the number of unordered pairs of distinct primes in Iₘ.
- B counts endpoints for which Iₘ contains at least three primes.

For each endpoint,

    uₘ + 1[kₘ ≥ 3] ≤ 1[m ≥ 1 and π(m) is even] + binom(kₘ, 2).

When kₘ = 0 this is immediate. When kₘ = 1 the last prime in the window has index π(m). When kₘ = 2 exactly one prime has even index. For kₘ ≥ 3, at most kₘ − 1 primes have even index, and binom(kₘ, 2) ≥ kₘ. Summing gives E(X) ≥ M − W + B.

## The two main terms

Every even-index prime p ≤ X − h belongs to h of the windows. Every prime belongs to at most h. The prime number theorem, together with h ∼ log(X)/16, therefore gives M/X → 1/32.

For t ≥ 0 let Aₓ(t) count the pairs of distinct primes below X at distance at most t. A pair at distance d belongs to at most max(h − d, 0) windows. Thus W ≤ ∫₀ʰ Aₓ(t) dt. For every fixed v > 0, Lemma 3.1 of Chung and Li gives

    limsup Aₓ(v log X) · log(X)/X ≤ 8v.

Consequently limsup W/X ≤ ∫₀¹⁄¹⁶ 8v dv = 1/64. To justify integration using only fixed v, rescale t = v log X, divide [0, 1/16] into finitely many equal intervals, and bound Aₓ by its value at each right endpoint. Take the limit superior for that fixed partition, then refine the partition. This also avoids any uniformity requirement near v = 0. [Chung and Li, Lemma 3.1](https://math.colgate.edu/~integers/n79/n79.pdf)

## The positive margin

Fix λ positive and strictly smaller than both 1/16 and the constant ε(3) in Mastrostefano’s theorem. For all sufficiently large X, at least cX integer starting points n ≤ X, for some fixed c > 0, have exactly three primes in [n, n + λ log n]. Discard starting points n > X − h, losing at most h = o(X).

For all remaining positive n, λ log n ≤ λ log X ≤ h − 1 once X is sufficiently large. The interval is contained in the integer window ending at m = n + h − 1. Different starting points give different endpoints, each below X. This proves B ≥ cX − o(X). [Mastrostefano, Theorem 1.1](https://arxiv.org/abs/1812.11784)

The finite inequality now gives liminf E(X)/X ≥ 1/32 − 1/64 + c = 1/64 + c. In particular η = c/2 works eventually. At X = 64n this gives at least n positive qualifying integers strictly below 64n, so a(n) < 64n for every sufficiently large n. Choose f(n) = 0 on that tail and f(n) = a(n) + 1 before it. Then f tends to zero and a(n) < 64n + f(n) for every positive n.

## Lean scope

The accompanying reduction proves the finite window inequality, sums it over all endpoints, and converts the three quantitative estimates to the exact registered theorem. Its three hypotheses are the lower bound for M, the upper bound for W, and a positive lower density for B. The analytic estimates above use the cited papers and the prime number theorem. Their Lean formalizations remain open.

## Kernel-checked links to the analytic inputs

[WindowMass.lean](WindowMass.lean) proves an exact telescoping identity and squeezes the number of marked primes between h times the prime count divided by two at the two endpoints, with integer rounding. [PairWeights.lean](PairWeights.lean) proves the triangular weight bound for every finite set of integers and every window width. [ShortIntervals.lean](ShortIntervals.lean) transfers a positive density of variable-length intervals containing exactly three primes to a positive density of the required fixed-width windows. The transfer includes integer rounding, endpoint effects and an explicit retained fraction c/4. Each file passed the pinned kernel. The corresponding axiom reports are [mass](window-mass.log), [pairs](pair-weights.log) and [short intervals](short-intervals.log).

The usual prime number theorem now implies the complete first hypothesis in [PrimeNumberTheorem.lean](PrimeNumberTheorem.lean), including the effect of the floor, the even-prime indexing, and an explicit boundary error of at most h². [LayerCake.lean](LayerCake.lean) verifies the discrete integration of the pair count and the coefficient 1/64 from a sieve slope of eight at window width at most log(X)/16. Both [the PNT deduction](pnt.log) and [the integration](layer-cake.log) passed the pinned Lean kernel.

## Complete deduction from the published estimates

[FromPublished.lean](FromPublished.lean) combines all three transfers and proves the exact registered OEIS statement from the usual prime number theorem, Chung and Li’s fixed-cutoff prime-pair upper bound, and the positive proportion of short intervals containing exactly three primes. The proof includes the finite-grid argument that turns fixed-cutoff bounds into a uniform estimate. The pinned kernel [audited the combined theorem](from-published.log). The three external results are explicit hypotheses and still need Lean proofs for an unconditional root submission.

The same argument gives a strict improvement for every residue class of the prime count and for any set of prime indices of positive lower density. [General bound and finite Lean inequality](MarkedIndices.md)
