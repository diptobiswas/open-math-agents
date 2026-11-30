# Every positive modulus admits a solution to the A266528 equation

For every integer m and every positive integer n there are positive integers x, y, z such that

$$m+x^5\equiv y^2+z^3\pmod n.$$

The witnesses can depend on n. Finding positive integers that satisfy the equality for each m is the open question posed by Zhi-Wei Sun. The formal statement of the congruence result is `MixedPowers.positive_congruence`. [Lean proof](Local.lean) · [Original conjecture](https://oeis.org/A266528)

## Every residue occurs modulo a prime

Let S(d) be the set of d-th powers in the field with p elements. Every nonzero value has at most d preimages, since a polynomial of degree d has at most d distinct roots. Including zero gives

$$|S(d)|\ge 1+(p-1)/d.$$

Apply the Cauchy–Davenport theorem first to S(2) and S(3), then add S(5). The reciprocal exponents sum to 31/30, so the three sets together reach every residue. Negation preserves fifth powers. Hence every m is a square plus a cube minus a fifth power.

## Lifting solutions and combining moduli

For p greater than five, a solution for nonzero m has a nonzero coordinate. The corresponding partial derivative is nonzero because 2, 3 and 5 are units. For m equal to zero, (x,y,z)=(1,1,0) is a smooth solution. The proof checks smooth solutions directly in the fields of orders 2, 3 and 5.

Fix the other two coordinates and write the equation as a polynomial f in the remaining one. At a solution t modulo a prime power, with the derivative invertible modulo p, choose s modulo p to cancel the next base-p digit of f(t) by replacing t with t plus s times that prime power. The higher Taylor terms vanish modulo the next power. Iteration gives solutions modulo every power of p.

The Chinese remainder theorem combines the three coordinates independently for coprime factors. Taking positive representatives gives the claimed positive integer solutions modulo n. In particular, testing congruences to any fixed modulus cannot disprove the original conjecture.

## Verification

The repository's pinned Lean 4.33.1 environment checked the file. Lean reports only `propext`, `Classical.choice` and `Quot.sound` for the prime theorem, the smooth-solution theorem, the arbitrary-modulus theorem and the theorem with positive integer representatives.
