# Every residue pair occurs in the Fibonacci-pair construction

Start with (1,1). From (a,b) one may form (b,a+b), and two available pairs may be multiplied coordinate by coordinate. OEIS A053403 lists positive integers missing from both coordinates. The original question asks whether that list is finite. [OEIS A053403](https://oeis.org/A053403) · [Left to Solve](https://lefttosolve.com/p/oeis-a053403)

For every positive modulus m and every two residues r and s, there is a generated pair (x,y) with x ≡ r and y ≡ s modulo m. Both x and y can be required to exceed any prescribed bound. This rules out an obstruction based only on residues of the two coordinates, even when several moduli are tested together. The finiteness question about exact integer values remains open.

## Proof

Write S(a,b) = (b,a+b). Modulo m, S is injective on the finite set of attainable pairs. It maps that set into itself, so it maps it onto itself. The inverse S⁻¹(a,b) = (b−a,a) therefore preserves attainability modulo m.

Three inverse steps from (1,1) produce (0,1), (1,0) and (−1,1). Multiplying by the last pair negates the first coordinate. Apply S once, negate the first coordinate, then apply S twice. This gives

    (a,b) → (b,a+b) → (−b,a+b) → (a+b,a) → (a,b+2a).

Starting at (1,0) and (1,1) now yields (1,t) for every residue t. Applying S⁻¹ to (1,r+1) gives (r,1). Multiplication by (1,s) completes the construction.

To make the coordinates exceed B, apply the result at a larger multiple M of m. Choose representatives of the desired residues strictly between B and M. Every natural-number lift of those representatives is already greater than B. [Lean proof against the registered inductive definition](Residues.lean)

## Reproducible checks

The construction program outputs a list of the original operations only. It implements each inverse by taking forward steps along a finite orbit. An independent evaluator checked 22,140 pairs, covering every pair of residues for every modulus from 1 through 40. For moduli up to 7 it also evaluated the certificates as exact positive integers before reducing them. Run `python3 witness.py` for the checks or `python3 witness.py 12 7 5` for one certificate. [Construction and verifier](witness.py)

A separate exhaustive integer enumeration found 133,694,759 distinct pairs with second coordinate at most 100,000. Exactly 508 positive integers in that interval are absent, and the largest is 55,487. Its output agrees term for term with Charlie Neder’s 508-entry OEIS table. [Reference table](https://oeis.org/A053403/b053403.txt) · [Enumeration source](enumerate.cpp)

The enumeration processes second coordinates in increasing order. An addition step reaching second coordinate n comes from a smaller second coordinate. A nontrivial product comes from a proper factorization of n, and the base pair is the only pair with second coordinate 1. Equal first coordinates are deduplicated for each fixed second coordinate. An induction on the generation rules shows that every first coordinate also occurs as a second coordinate, so the enumeration tests absence from both.

Compile with `c++ -O3 -std=c++17 enumerate.cpp -o enumerate` and run `./enumerate 100000 absences.txt`. The Lean file was checked using `lake env lean` in the pinned formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with the registered A053403 statement module built. Both modular theorems print their axiom dependencies.

## How many distinct coordinates must occur?

Let V(X) count the positive integers up to X that occur as coordinates. For every nonnegative integer j, the kernel-checked inequality is

    4^j ≤ 2 V(5·3^j)².

In particular V(X) grows at least as fast as a positive constant times X raised to log(2)/log(3), an exponent greater than 0.63. To see this for every large X, choose j with 5·3^j ≤ X < 5·3^(j+1) and use monotonicity. [Lean counting proof](Count.lean)

Start at (1,2). Give every pair (a,b) two children, (b,a+b) and (a,2b). The latter is obtained by multiplying by (1,2). For 0 < a < b the children's second-to-first ratios lie on opposite sides of 2. Each operation is injective, so level k has exactly 2^k distinct generated pairs.

Assign weight 5a+12b to a pair. The two children together weigh 17a+41b, at most 41/12 times the parent’s weight. Level 2j therefore has total weight at most 29·3^j·4^j, using 41² ≤ 3·4·12². A pair with b > 5·3^j weighs more than 60·3^j. At least half of the 4^j pairs have both coordinates at most 5·3^j. Every such pair lies in the Cartesian square of the represented integers up to that threshold, proving the bound.
