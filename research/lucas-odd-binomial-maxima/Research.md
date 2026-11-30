# Every Lucas-odd number belongs to A094350

**Theorem.** If the minimal Lucas representation of $n$ ends in $1$ or in $1010$, then
$$
M(n)=\max_{0\le j\le i\le n}\binom{i}{j}\binom{n-j}{n-i}
$$
is not a square. This proves Geoffrey Caveney's proposed inclusion $\mathrm{A399306}\subseteq\mathrm{A094350}$. [A399306](https://oeis.org/A399306) · [A094350](https://oeis.org/A094350) · [Definition of the maximum](https://oeis.org/A094291)

## A criterion between consecutive squares

Write $d=i-j$, $a=j$, $b=n-i$. Thus $a+b+d=n$, and the product is $\binom{a+d}{d}\binom{b+d}{d}$. For fixed $d$, increasing $a$ by one and decreasing $b$ by one when $a+1\le b$ multiplies the product by
$$
\frac{(a+d+1)b}{(a+1)(b+d)}\ge 1 .
$$
The numerator minus the denominator is $d(b-a-1)$. By symmetry, the maximum at that $d$ is achieved for $a=\lfloor(n-d)/2\rfloor$, $b=\lceil(n-d)/2\rceil$. Call this central value $C_d$.

For $0\le k<n$, taking the ratio of consecutive central values gives
$$
\frac{C_{k+1}}{C_k}=
\begin{cases}
\displaystyle\frac{(n+1)^2-(k+1)^2}{4(k+1)^2} & n-k\text{ even},\\
\displaystyle\frac{(n+1)^2-k^2}{4(k+1)^2} & n-k\text{ odd}.
\end{cases}
$$
In particular $C_{k+1}>C_k$ exactly when $(n+1)^2$ exceeds the threshold $4(k+1)^2+(k+1)^2$ or $4(k+1)^2+k^2$, respectively. The thresholds strictly increase since both summands are nondecreasing and the first strictly increases.

Suppose that $n+1=2r+d$ with $r,d\ge1$ and
$$
d^2<r(r+d)<(d+1)^2. \tag{1}
$$
At $k=d-1$ the ratio is $r(r+d)/d^2>1$. At $k=d$ it is $r(r+d)/(d+1)^2<1$. Hence $M(n)=C_d$. Set $B=\binom{r-1+d}{d}$. The other central factor is $\binom{r+d}{d}=B(r+d)/r$. Therefore $M(n)=B^2(r+d)/r$. If $M(n)=z^2$, then $r(r+d)=(rz/B)^2$. An integer that is the square of a rational is the square of an integer, contrary to (1).

## Locating the maximum using the Lucas digits

Let $S$ be the set of positions of the $1$s, with $n=\sum_{i\in S} L_i$. Here $L_0=2,L_1=1$, and $F_0=0,F_1=1$ are the corresponding Fibonacci numbers. Write $f=\sum_{i\in S}F_i$, $t=(\sqrt5-1)/2$, and $E=\sum_{i\in S}(-t)^i$. The Fibonacci recurrence and the first two terms give $L_i-\sqrt5 F_i=2(-t)^i$ and $L_i\equiv F_i\pmod 2$ for every $i$. Thus $n=\sqrt5 f+2E$ and $n\equiv f\pmod2$. We use $t^2=1-t$, so $1-t^2=t$.

**Ending in 1.** Position 0 is present and positions 1 and 2 are absent. Bounding the remaining finite sum by the full negative and positive geometric tails gives
$$
1-\frac{t^3}{1-t^2}<E<1+\frac{t^4}{1-t^2},
\qquad t<E<1+t^3.
$$
Take $d=f+1$. Then $D=n+1-\sqrt5 d=1+2E-\sqrt5$ is positive since $2t+1=\sqrt5$. At the upper endpoint $D<1+2(1+t^3)-\sqrt5=\sqrt5-1<7/4$.

**Ending in 1010.** Positions 1 and 3 are present and 0, 2 and 4 are absent. The sum of all negative odd powers starting at 1 is $-t/(1-t^2)=-1$, and the positive tail can start only at position 6. Hence
$$
-1<E<-t-t^3+\frac{t^6}{1-t^2}=-t-t^3+t^5.
$$
Take $d=f-1\ge2$. Now $D=1+2E+\sqrt5>\sqrt5-1>0$, while $D<1+2(-t-t^3+t^5)+\sqrt5=3\sqrt5-5<7/4$. The last inequality follows from $\sqrt5<9/4$.

In either case $0<D<7/4$, and $n-d$ is odd. Since $n+1=\sqrt5 d+D>2d$, there is an integer $r\ge1$ with $n+1=2r+d$. Finally
$$
0<(n+1)^2-5d^2=2\sqrt5 dD+D^2<8d+4.
$$
Indeed $2\sqrt5(7/4)<8$ and $(7/4)^2<4$. Substituting $n+1=2r+d$ turns these two strict inequalities into (1), proving the theorem.

## Independent numerical check

The companion script enumerates all 38,196 Lucas-odd integers up to 100,000 and verifies the predicted strict inequalities by integer arithmetic. For all 58 such inputs up to 150 it also evaluates every binomial product in the original maximum and tests the result for being a square.
