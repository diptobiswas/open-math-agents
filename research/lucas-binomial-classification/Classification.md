# Which binomial product maxima are nonsquares?

**Theorem.** The minimal Lucas representations of the members of A094350 are exactly the words ending in $1$, or ending in $1010$ followed by zero or more copies of $0010$. The latter case includes $41$, $117$ and $164$, the first three terms outside A399306. This proves both directions of the digit pattern proposed by Geoffrey Caveney. The natural density of A094350 is $2/5$. [OEIS A094350](https://oeis.org/A094350)

There is also an integer test requiring no binomial coefficients. Put $d=\lfloor(n+1)/\sqrt5\rfloor$. Then $M(n)$ is nonsquare exactly when
$$
n-d\text{ is odd},\qquad 5(n+1)^2<(5d+4)^2. \tag{1}
$$
For instance, $n=41$ gives $d=18$ and $5\cdot42^2=8820<94^2=8836$. A separate consequence identifies the ties observed by M. F. Hasler as exactly $n=F_{4j+3}-1$, $j\ge0$. [A094350, comments](https://oeis.org/A094350)

## An exact cut on a rotation

Use the central values $C_k$ and the ratio test from the [proof of the Lucas-odd inclusion](https://github.com/diptobiswas/open-math-agents/blob/b5cb3585daf438a8ec05af124f5a460621538654/research/lucas-odd-binomial-maxima/Research.md). If $n-d$ is even, the maximum is the central square $C_d$. If $n-d$ is odd, the maximum can only be $C_d$ or $C_{d+1}$. The second is a square. The first strictly exceeds the second precisely when $(n+1)^2<4(d+1)^2+d^2$. In this case the integer $r=(n+1-d)/2$ satisfies $d^2<r(r+d)<(d+1)^2$, which proves $C_d$ nonsquare by the rational square factor in the linked proof. A tie gives the same square as $C_{d+1}$. The initial values $n=0,1$ both give 1. This also follows from the ratio test.

The quantities on both sides of $(n+1)^2<5d^2+8d+4$ are integers. Multiplying by five, their separation in a strict inequality is at least five, while $5(5d^2+8d+4)=(5d+4)^2+4$. This gives (1). Equivalently, the fractional part of $(n+1)/\sqrt5$ is less than $4/5$ and $n-d$ is odd. Consequently (1) has the single interval formulation
$$
\left\{\frac{n-(n+1)/\sqrt5}{2}\right\}\in(1/10,1/2). \tag{2}
$$
Indeed subtracting a fractional part $t\in(0,1)$ from the odd integer $n-d$ and dividing by two gives fractional part $(1-t)/2$. For an even integer it gives a fractional part greater than $1/2$. The sequence in (2) is a translate of an irrational rotation and is uniformly distributed modulo one. The interval length is $2/5$, giving the natural density. [H. Weyl, *Über die Gleichverteilung von Zahlen mod. Eins*](https://doi.org/10.1007/BF01475864)

## Reading the exact Lucas suffix

Keep the notation $t=(\sqrt5-1)/2$, $E=\sum_{i\in S}(-t)^i$ and $f=\sum_{i\in S}F_i$ for the selected Lucas positions. Then $n-\sqrt5 f=2E$ and $n-f$ is even. Endings in $1$ were established in the linked proof. If bit 0 is absent, summing the full negative and positive geometric tails gives $-1<E<t$. After discarding the integer $(n-f)/2$, the rotation in (2) is
$$
-\frac{1+2E}{2\sqrt5}.
$$
This lies in $(-1/2,1/(2\sqrt5))$. Its negative part wraps into $(1/2,1)$ modulo one. Its positive part is always below $1/2$. Hence (2) is equivalent to
$$
E<c,\qquad c=-\frac{5+\sqrt5}{10}.
$$

This last comparison yields an exact four-bit rule for any finite nonadjacent digit string, with bits read from the least significant end.

* If bit 1 is absent, even the sum of all remaining negative terms starting at position 3 exceeds $-t^3/(1-t^2)=-t^2>c$ for a finite word.
* If bits 1 and 3 are present, bits 0, 2 and 4 must be absent. Thus $E<-t-t^3+t^6/(1-t^2)=-t-t^3+t^5<c$, using $t^2=1-t$.
* If bit 1 is present and bit 3 is absent, the low block is exactly $0010$. Deleting it gives a new sum $E'$ with $E=-t+t^4E'$. Since $c=-t+t^4c$, one has $E<c$ exactly when $E'<c$.

The empty string has $E=0>c$. Iterating proves the asserted suffix characterization.

## When an odd central value ties an even one

An equality of adjacent central values can occur only when $n-d$ is odd, because $(n+1)^2=5(d+1)^2$ has no solution. The other boundary equality is
$$
(5d+4)^2-5(n+1)^2=-4. \tag{3}
$$
For completeness, every positive solution $(x,y)$ of $x^2-5y^2=-4$ is $(L_{2j+1},F_{2j+1})$. The coordinates have the same parity. For $y\ge2$, the map $(x,y)\mapsto((3x-5y)/2,(3y-x)/2)$ gives another positive solution with smaller $y$, since $2y\le x<\sqrt5 y$. The unique base case is $(1,1)$. The inverse map sends the Lucas and Fibonacci pair at odd index $m$ to the one at $m+2$, as follows from their recurrences. The odd-index Lucas numbers alternate $1,4$ modulo 5, starting with $L_1=1,L_3=4$, because their recurrence is $u_{j+2}=3u_{j+1}-u_j$. Therefore $x\equiv4\pmod5$ selects precisely indices $4j+3$. Conversely those pairs give $d=(x-4)/5\ge0$, $n=y-1$, and $n-d$ odd by parity. Equation (3) is exactly the threshold equality, hence the two central values attain the maximum. This gives $1,12,88,609,4180,\ldots$. [OEIS A081009](https://oeis.org/A081009)

## Verification

The companion Lean file verifies the all-input integer criterion and the complete Lucas-language equivalence, including both directions and the boundary cases. The density and tie results above are written deductions. The Python script compares the independent integer and Lucas tests for every $0\le n\le1{,}000{,}000$, obtaining 400,000 nonsquare maxima, and directly evaluates the original double maximum through $n=150$.
