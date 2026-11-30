# A solution of the three-power decimal digit conjecture in A247047

The only positive integers whose square, cube and fourth power have respectively two, three and four distinct decimal digits are **6, 8 and 15**. The conjecture appears in a comment on A247047. The sequence itself imposes only the first two conditions and is infinite. [OEIS entry](https://oeis.org/A247047)

## A finite suffix check

Write the proposed root as $10^h x$ with $10\nmid x$. Each of $x^2,x^3,x^4$ has at most two, three and four digits respectively, counting distinct digit values. When $h>0$, zero must also be counted in each set. For $x<10^4$, direct enumeration gives $6,8,15$ for $h=0$ and no solutions for $h>0$. Their powers are $(36,216,1296)$, $(64,512,4096)$ and $(225,3375,50625)$.

Suppose $x\ge10^4$. The last eight decimal places in every power are actual digits. Start with the nine nonzero unit digits of $x$. Extend a residue at precision $j-1$ with each possible next digit and retain it exactly when the last $j$ places of its three powers obey their digit limits. This is exhaustive since truncating an admissible suffix preserves all three upper bounds. At precision eight, 37 residues survive. Inspection of all 37 gives the following properties for some $t\in\{1,2,3\}$ and sign $\epsilon\in\{1,-1\}$.

* Both 0 and $t^2$ occur in the square suffix. Thus **every** digit of $x^2$ is either 0 or $t^2$.
* $x^2\equiv t^2\pmod {10^5}$ and $x\equiv\epsilon t\pmod {10^4}$.

The accompanying short program reproduces the small check and the entire suffix certificate. [Verifier](verify.py)

## The first nonzero digit

Divide every digit of $x^2$ by $t^2$. This gives an integer $M=x^2/t^2$ with all digits 0 or 1. Since $t^2\mid x^2$ and $t=1,2,3$, we have $t\mid x$. Set $v=\epsilon x/t$, so $v^2=M$ and $v\equiv1\pmod {100}$. The bottom five digits of $M$ are 00001. Indeed, multiplying its binary-valued decimal digits by $t^2$ causes no carries. As $x\ge10^4$, there is another 1. Write $M=1+10^s A$ with $s\ge5$, where $A$ has only zero and one digits and ends in 1.

The factorization $(v-1)(v+1)=10^s A$ gives $10^{s-1}\mid v-1$, since $v+1$ has precisely one factor of two and no factor of five. In particular $|v|\ge10^{s-1}-1$. All positions in $x^3$ up to and including position $2s-2$, numbering from zero, are genuine decimal positions: $(10^{s-1}-1)^3>10^{2s-2}$ for $s\ge5$.

Put $Y=10^s A$. The exact identity
$$8v^3-(8+12Y+3Y^2)=-(v-1)^3(3v+1)$$
now gives the following decimal congruence:
$$v^3\equiv1+15\cdot10^{s-1}A+375\cdot10^{2s-3}A^2\pmod {10^{2s-1}}.$$
Indeed, $8\cdot 10^{2s-1}$ divides $10^{3s-3}$ for $s\ge5$. We examine the positive cube $x^3=\epsilon t^3 v^3$. For a negative sign, all decimal digits of the negative of an integer with nonzero units digit, except its units digit, are the nines' complements of the corresponding digits of the original integer. This rule also holds for signed residues modulo any power of ten.

## The cube cannot have just three digits

For $t=3$, the low constant is 27. With a positive sign the cube already contains 7, 2 and 0; with a negative sign it already contains 3, 7 and 9. At position $s-1$ the linear coefficient $27\cdot15=405$ contributes a 5, or its complement 4. This is a fourth digit in either case.

For $t=2$, the low constant is 8. The linear term is $12\cdot10^s A$. Its digits at positions $s,s+1$ are 2 and either 1 or 3, since the second digit of $A$ is 0 or 1. With a positive sign these supply two new digits in addition to 8 and 0. With a negative sign they supply 7 and either 8 or 6, in addition to 2 and 9. The quadratic term has not yet begun at either position because $s\ge5$.

For $t=1$, examine $v^3$ as a signed residue before applying the sign. The digit at position $s-1$ is 5 and the one at $s$ is 1 or 6. In the positive case the cube already contains 0, 1 and 5, so a 6 would itself settle the case. In the negative case the cube already contains 9, 4 and either 8 or 3. Thus any further digit of the signed residue outside $\{0,1,5,6\}$ at a position above zero gives a fourth distinct digit of the positive cube.

Such a digit always occurs at position $2s-2$. The digits of $15A=10A+5A$ belong to $\{0,1,5,6\}$, since the summands add without carry. As $A$ is odd, $375A^2\equiv75\pmod {100}$. Hence at position $2s-2$ the quadratic term contributes 7 and the preceding position contributes at most one carry. The resulting digit belongs to $\{7,8,9,2,3,4\}$, disjoint from $\{0,1,5,6\}$. This exhausts the last case and proves the claim.
