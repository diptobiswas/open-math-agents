# A short finite certificate for OEIS A128276

At the bound of two billion, the five-prime search can be checked by considering the **product of the two largest primes** as a single integer. This leaves 676 strictly ordered products requiring a final divisor-sum check. The Python verifier takes no input and uses only the standard library.

Let the five distinct odd primes be a < b < c < r < q. Repeated factors already give a composite divisor sum. Set K = 2abc and x = rq. The search visits the 4,547 increasing prime triples with abc³ ≤ 2,000,000,000. It suffices to enumerate a, b, c below 512, because ab ≥ 15 and 15 × 512³ exceeds the bound. For each triple, x lies in the interval from c² + 1 to ⌊2,000,000,000/(abc)⌋.

For each divisor d of K, one factor pair of Kx is (dx, K/d). For a prime p ≤ 229 with p not dividing d, the corresponding sum is divisible by p exactly when x ≡ −(K/d)/d modulo p. If p ≤ c, x cannot be a multiple of p either. The verifier represents the interval by bits and removes these periodic residue classes. The sums exceed 229 since their square is at least 4Kx and the smallest eligible product of five distinct odd primes is 15,015.

Exactly **1,648** pairs of a prime triple and a residual integer survive. Trial division classifies them as follows.

| Type of residual integer | Count |
| --- | ---: |
| Prime | 782 |
| Prime square | 2 |
| At least three prime factors, counted with multiplicity | 184 |
| Two distinct primes with their smaller one at or below c | 4 |
| Two distinct primes above c | 676 |

For each of the last 676 inputs, enumerate the 32 factorizations that place q on the first side of the factor pair. A prime at most 229 divides at least one sum. This proves the exclusion at the registered bound. The relaxed triple bound includes some prefixes that cannot extend to five ordered primes. Using the next two actual primes after c leaves 4,298 prefixes and 1,646 residual integers. The relaxed bound shortens the formal argument.

Run `python3 prefix_certificate.py` to reproduce every count and final exclusion. The checked output is in `prefix-certificate.log`.

## Independent execution in the pinned Lean toolchain

The accompanying Lean program uses a separate certificate. Each prime triple has a list of selected trial primes and a list of proposed leftovers. The program verifies every linear residue before clearing it, checks every proposed leftover for exclusion, and tests that no other bit survives. The source uses blocks of 524,288 bits. Its global coverage check compares the 257 prefix groups against an independently defined enumeration of the two smallest primes. The final report was obtained by executing the full program with the repository's Lean 4.33.1 toolchain.

```
groups 257, prefixes 4547, failures 0, coverage true
```

This is executable Lean evidence for the entire finite claim. The file carries its numeric data inline. Kernel replay of the full finite claim is a separate step. The previously published reduction contains the kernel proof of conditional existence.

```sh
python3 prefix_certificate.py
lake env lean NumericalCheck.lean
```

## Kernel proof for the 676 remaining products

[Terminal.lean](Terminal.lean) lists all 676 inputs in strictly increasing order. For each input it proves that one divisor of twice the input has a composite complementary sum. The pinned Lean kernel checked the list length, strict ordering and every individual witness. Its [axiom report](terminal-v3.log) records no axioms for the length or ordering and only propositional extensionality and quotient soundness for the exclusion theorem. The coverage statement connecting all eligible products to the list is a separate part of the argument.

## Kernel proof for the entire 3, 5, 7 family

[FirstFamily.lean](FirstFamily.lean) proves that for all primes 7 < r < q with 105rq ≤ 2,000,000,000, there is a factorization de = 210rq and an integer 2 ≤ t ≤ 229 strictly below d + e that divides d + e. The proof certifies 37 blocks of up to 524,288 possible values of rq and checks the residual values separately. The [pinned checker verdict](first-family-verdict.json) accepts the first hypothesis in reduction R1 with only the three allowed axioms.

## Full registered theorem

[Solution.lean](Solution.lean) proves both halves of the registered statement using only its statement file as an import. The pinned [checker verdict](root-verdict.json) accepts the theorem with the three allowed axioms. To evaluate all 4,547 prefix certificates in the kernel, the proof checks the residues before removing them and uses structurally recursive trial division on the proposed leftovers. The finite exclusion has bound two billion. The second half proves existence for every positive index assuming Dickson’s prime tuple conjecture.

### Smaller certificate for upstream replay

[Compact.lean](Compact.lean) contains the standalone proof submitted on the updated PR. The revised residue masks leave only the 1,648 actual survivors, compared with 9,193 candidate exceptions in the first kernel-accepted proof. The prime-prefix table is certified once by an explicit enumeration. The [pinned checker verdict](compact-verdict.json) accepts both parts of the root theorem.
