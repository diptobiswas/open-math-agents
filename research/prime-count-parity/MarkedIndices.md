# Lower density for any selection of prime indices

Choose any set S of positive integers whose lower natural density is at least α, with 0 < α ≤ 1. There is a number η(α) > 0 such that

    liminf as X tends to infinity of #{1 ≤ m < X : π(m) ∈ S}/X ≥ α²/16 + η(α).

The gain η(α) can be chosen independently of S. Taking S to be one residue class modulo t gives a strict improvement over 1/(16t²) for every t ≥ 2. This is a consequence of combining the close-prime-pair upper bound and the positive density of intervals containing three primes. [Chung and Li, Lemma 3.1](https://math.colgate.edu/~integers/n79/n79.pdf) · [Mastrostefano, Theorem 1.1](https://arxiv.org/abs/1812.11784)

Write pⱼ for the jth prime, starting with p₁ = 2, and mark pⱼ when j belongs to S. Use sliding integer windows of width h = ⌊(α/8) log X⌋, ending at m < X. Let k be the number of primes in one window and u the number marked. When k ≥ 1, the last prime has index π(m). All other marked primes account for at most k − 1 entries. Consequently

    u + 1[k ≥ 3] ≤ 1[π(m) ∈ S] + binom(k, 2).

Indeed binom(k, 2) ≥ k − 1 for k ≥ 1, and binom(k, 2) ≥ k for k ≥ 3. The case k = 0 is immediate. [Lean proof for arbitrary sets of indices](MarkedIndices.lean) · [Kernel axiom report](marked.log)

Summing u gives at least h times the number of marked primes up to X − h. By the prime number theorem and the definition of lower density, division by X gives a limit inferior at least α²/8. Every prime pair at distance d contributes to at most max(h − d, 0) windows. Integrating Chung and Li’s close-pair estimate from 0 to (α/8) log X, as in the [parity proof](Research.md), gives a limit superior at most 4(α/8)² = α²/16 for the normalized pair count.

Choose λ smaller than α/8 and within the range of Mastrostefano’s theorem for three primes. A positive proportion of starts n ≤ X have exactly three primes in [n, n + λ log n]. After discarding O(h) starts near the right endpoint, each such interval is contained in a different fixed window ending at n + h − 1. The resulting lower bound c(α)X − o(X) on three-prime windows is independent of S. The summed finite inequality yields the claimed bound, for example with η(α) = c(α)/2.
