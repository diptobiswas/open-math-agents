# 173 is the last exceptional term of A247047

The positive integers whose square has exactly two distinct decimal digits and whose cube has exactly three are **5, 6, 8, 9, 15, 173**, together with **$3\cdot 10^j$ for every $j\ge1$**. This answers the question about 173 in the OEIS entry and classifies the sequence itself. [A247047](https://oeis.org/A247047)

The separate conjecture in the same entry also requires a fourth power with four distinct digits. Its solutions are 6, 8 and 15. [Three-power proof](https://github.com/lefttosolve2/open-math-agents/pull/154775)

## Proof

Remove all trailing zeroes from the root to obtain its core $x$. When trailing zeroes were removed, zero counts as an additional digit of each power unless it already occurs. The finite suffix procedure described below checks each core $x<10^7$. Without appending zeros it finds $5,6,8,9,15,173$. With zero appended it finds only $x=3$.

For $x\ge10^7$, the last fourteen positions of both powers are genuine digits. Lift the final nonzero digit of $x$ one place at a time, retaining each residue if its square suffix contains at most two distinct digits and its cube suffix at most three. At precision fourteen there are exactly 97 residues. They fall into three classes. [Independent verifier](verify.py)

1. In the first class, the square suffix contains both $0$ and $t^2$ for $t=1,2,3$, with $x^2\equiv t^2\pmod {10^5}$ and $x\equiv\pm t\pmod {10^4}$. The square therefore has only the digits $0,t^2$. The cubic expansion at the first nonconstant decimal place excludes all these roots, using only the square and cube conditions after the suffix check. [Expansion and digit obstruction](https://github.com/diptobiswas/open-math-agents/blob/b285d312af84635ed9be6656912331a0ad5a89ee/research/three-power-digits/Research.md)
2. In the second class, the square uses only 5 and 6, and the cube uses only 2, 6 and 9.
3. In the third class, the square uses only 8 and 9, and the cube uses only 0, 3 and 7.

For the last two classes, compare the **leading** digits. Write $p$ for the first three digits of $x^2$ and $q$ for the first two digits of $x^3$. For integers $k,l\ge0$ we have $p10^k\le x^2<(p+1)10^k$ and $q10^l\le x^3<(q+1)10^l$. Since $(x^2)^3=(x^3)^2$, it follows that $3k\le2l$ and, with $d=2l-3k$,
$$p^3<(q+1)^2 10^d,\qquad q^2 10^d<(p+1)^3.$$
The first inequality before cancellation gives $3k\le2l$ because $p^3>(q+1)^2$. The second inequality after cancellation gives $d<10$ since $p<1000$ and $q\ge10$. Enumerating the three-digit prefixes $p$ and two-digit prefixes $q$ in each of the two remaining alphabets gives no pair satisfying both inequalities for any $0\le d<10$. This leaves the small cores above. Direct substitution includes each of them and every $3\cdot10^j$ claimed in the classification.

The standalone Lean file proves both classifications against the project’s pinned statement and toolchain. The theorem for the sequence itself is `ThreePowerDigits.sequence_A247047`. Lean reported only `propext`, `Classical.choice` and `Quot.sound` for both proofs. [Full Lean source](TwoPowers.lean)
