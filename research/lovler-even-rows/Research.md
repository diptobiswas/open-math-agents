# Even entries in Lovler’s sieved multiplication tables

Every row of A327263 with index at least 3 contains infinitely many even entries. There is a simple family of witnesses. For every prime p larger than the row index i and congruent to −1 modulo i, the even number 2p occurs in that row. This answers David Lovler’s all-row infinitude question in the September 2020 comments. [OEIS A327263](https://oeis.org/A327263/internal)

## Which even entries survive?

Write an even candidate as 2u. In the table defining row i, factors must have indices greater than 1. Two even indices 2a and 2b produce 2iab. An even index 2a and an odd index 2b+1 produce 2a(ib+1), in either order. Two odd indices produce an odd entry. Here a and b are positive.

Consequently 2u appears in row i exactly when i does not divide u and no divisor of u greater than 1 is congruent to 1 modulo i. For a prime p greater than i this reduces to a single test on p itself. Taking primes in the class −1 modulo i gives infinitely many witnesses by Dirichlet’s theorem, since i ≥ 3 makes that class distinct from 1. For example, row 4 contains twice every prime congruent to 3 modulo 4 that exceeds 4.

## Consecutive even candidates

The even numbers 2 through 2(i−1) all survive. The next one, 2i, is missing. Beyond this initial run, any block of i−1 consecutive even candidates contains a missing entry. Its halves include an integer congruent to either 0 or 1 modulo i, and that integer is at least i. This proves the upper bound i−2 on the length of every subsequent run. The source also asks whether infinitely many later runs attain this bound.

## The fourth row and Sophie Germain primes

From 8 onward, a pair of consecutive even candidates survives in row 4 exactly when it has the form **4p, 4p+2**, where **p and 2p+1 are prime and p is congruent to 3 modulo 4**. The first examples from this construction are 12 and 14, 44 and 46, and 92 and 94. Lovler’s assertion that pairs of consecutive even entries keep occurring in row 4 is therefore equivalent to infinitude of this class of Sophie Germain primes.

To see this, write the pair as 2u and 2(u+1). After the initial run, the two halves must respectively be 2 and 3 modulo 4. In an odd half greater than 1, every nontrivial divisor must be 3 modulo 4. Such a half is prime, since a factorization into two nontrivial divisors would make it 1 modulo 4. For an even half equal to twice an odd integer, removing the factor of two preserves exactly the same divisor test. Applying these facts to both halves gives the stated equivalence in both directions.

## Verification and scope

[EvenRows.lean](EvenRows.lean) imports the registered definitions of the table and its rows. Lean checked the divisibility criterion, the first run, the later run bound, the infinitude theorem, and the Sophie Germain equivalence against formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its printed axioms are `propext`, `Classical.choice`, and `Quot.sound`. In a configured Left to Solve checkout, build `OMAStatements.S_oeis_a327263` and run `lake env lean` on the file.

The registered Left to Solve question concerns the precise semiprime characterization in row 3. This note addresses Lovler’s additional claims about all rows and uses the same definition of membership. [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a327263.lean)
