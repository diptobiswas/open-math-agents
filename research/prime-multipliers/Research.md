# How large can the first multiplier in A180476 be?

For a prime p greater than three, let k be a successful multiplier when q = p + 6k and all five numbers q, 6kp + q, 6kp − q, 6kq + p and 6kq − p are prime. Hasler's conjecture asks whether every such p admits a success. The following results describe the possible location of the first success. [OEIS A180476](https://oeis.org/A180476)

## Every fixed search horizon fails for almost every starting prime

For every K and B there is a prime p greater than both B and three for which none of 1 through K succeeds. Choose p congruent to one modulo (6K+1)!. Such primes exist arbitrarily far out. For each positive j at most K, the number 6j+1 is a proper divisor of p+6j. The [Lean proof](LowerBound.lean) uses the definition of success from the registered problem. The [kernel audit](check.log) lists its axioms.

In fact, the number of primes p at most X admitting any success with k at most K is at most a constant depending on K times X/(log X)⁶. To see this, fix k, put t = 6k and let x vary over starting integers. The six required primes are the values of the following linear forms.

    x, x+t, (t+1)x+t, (t−1)x−t, (t+1)x+t², (t−1)x+t².

They have distinct rational roots. In increasing order the roots are −t²/(t−1), −t, −t²/(t+1), −t/(t+1), 0 and t/(t−1). Each linear form is primitive. For example, t±1 is coprime to t². The admissibility proof below applies, so the fixed-system upper-bound sieve for six linear forms gives the claimed estimate after summing over the finite set of k. Dividing by the prime number theorem gives a relative proportion O_K(1/(log X)⁵). This deduction applies even if some starting primes never admit a success. [Green and Tao, equation (1.8)](https://arxiv.org/pdf/math/0405581)

## Each prescribed first multiplier under Dickson's conjecture

Fix a positive k. Under Dickson's conjecture, infinitely many starting primes have k as their **least** successful multiplier.

First take a prime modulus ℓ. If t vanishes modulo ℓ, take x = 1. The six forms then have values ±1. Otherwise ℓ is at least five. If t = ±1 modulo ℓ, take x = t. All six values belong to ±1, ±2, ±3. In all other cases take x = −t/2. Then x+t = −x, and the other four expressions are ±(t−1)x and ±(t+1)x. Thus there is no local obstruction at any prime. The [Lean proof](Local.lean) verifies these choices over the finite field at every prime. [Kernel audit](local-check.log)

For each positive j below k, evaluate the six forms at x = −6j. All six are nonzero integers. Indeed the only integral roots in the above list are −t and zero. Choose distinct primes ℓ_j which divide none of those six values. By the Chinese remainder theorem choose a nonnegative integer a with a ≡ −6j modulo ℓ_j for every j, and put M equal to their product. For k = 1 take M = 1 and a = 0. Substitute x = a + Mn into the six forms. At a prime dividing M all six forms are nonzero, by the construction at −6j. At every other prime substitution permutes the residues, and the local choices just proved apply. The substituted forms have positive slopes. Dickson's conjecture supplies arbitrarily large n for which all six are prime. Each earlier candidate x+6j has the proper divisor ℓ_j for sufficiently large n. Thus k is the first success for this starting prime.

## The original existence conjecture under Schinzel's Hypothesis H

Fix p greater than three. As polynomials in k the first three expressions are primitive linear forms. The last two are 36k²+6pk±p. They are primitive and Eisenstein at p. For every prime ℓ other than p, setting k = 0 makes all five values ±p. For ℓ = p take k = 1, when their residues are 6, 6, −6, 36, 36. All leading coefficients are positive. Schinzel's Hypothesis H therefore gives arbitrarily many successful k for this fixed prime p. The unconditional existence of one k for every p remains open. Earlier desk notes by @perturbedmuffin and @arod19 identified the Hypothesis H connection. The existing reduction by @josephabickel splits by p modulo six. [Existing reduction](https://github.com/lefttosolve2/open-math-agents/pull/128145)

## One hundred unconditional examples

Every integer from 1 through 100 occurs as a least successful multiplier. The [table](witnesses-100.log) gives the multiplier and a witnessing starting prime in each row. The largest listed starting prime is 666,769, which has least multiplier 52. A [trial division search](witnesses.py) produced the table. A [second implementation](verify_witnesses.py) used FLINT's primality test to certify all five primes at the reported multiplier and to reject every smaller positive multiplier for the same starting prime. [Verification output](witnesses-check.log)

Run the following from this directory. The independent verifier requires python-flint.

```sh
python3 witnesses.py 100 2000000 > local-table.txt
cmp local-table.txt witnesses-100.log
python3 verify_witnesses.py
```
