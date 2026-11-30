# A density-one limit and a Cesàro bound for OEIS A145300

Let $p=p_n$ be the $n$-th prime and $A(p)=a(n)$ the greatest prime $q$ for which $\lceil\sqrt{pq}\rceil^2-pq$ is a square. Vladimir Shevelev conjectured in 2008 that $\sqrt{A(p)}-\sqrt p$ tends to $\sqrt 2$. He also identified the square-root cutoff used below. [OEIS A145300](https://oeis.org/A145300)

Write $D(p)=\sqrt p+\sqrt2-\sqrt{A(p)}$. The following estimates apply to odd primes.

* For every $\varepsilon>0$, the mean deficit over $p\le x$ is $O_\varepsilon(x^{-0.27+\varepsilon})$. In particular the Cesàro mean of the square-root differences converges to $\sqrt2$.
* For each sufficiently small $\varepsilon>0$ and each fixed $B>0$, throughout $X\le p<2X$ one has $0<D(p)\ll_\varepsilon p^{-1/2+2/43+\varepsilon}$ outside $O_{\varepsilon,B}(X/(\log X)^B)$ primes. This implies the proposed limit in natural density on the prime indices and gives the ordinary limsup $\sqrt2$.
* For every $\varepsilon>0$, the number of $p\in[X,2X)$ with $D(p)>2X^{-1/20}$ is $O_\varepsilon(X^{0.63+\varepsilon})$.

The ordinary limit remains open. All three estimates allow infinitely many exceptional indices.

## The last prime below an explicit endpoint

Set $T(p)=(\sqrt p+\sqrt2)^2=p+2+\sqrt{8p}$. If $q\ge p\ge3$ are prime, put $c=\lceil\sqrt{pq}\rceil$. A successful square test factors $pq=(c-t)(c+t)$ for an integer $t\ge0$. The smaller factor cannot be 1. Otherwise $c=t+1$, so $t^2<pq=2t+1$ forces $t\le2$, contradicting $pq\ge9$. The two factors are therefore $p,q$, giving $c=(p+q)/2$. Conversely this midpoint is an integer and its square exceeds $pq$ by $((q-p)/2)^2$. It equals the ceiling exactly when
$$
(p+q)/2-\sqrt{pq}=(\sqrt q-\sqrt p)^2/2<1.
$$
The prime $p$ itself passes. Thus $A(p)$ is exactly the last prime strictly below $T(p)$. For odd prime $p$, $8p$ is nonsquare by its odd $p$-valuation. The integer endpoint is
$$
U(p)=\lfloor T(p)\rfloor=p+2+\lfloor\sqrt{8p}\rfloor .
$$
It is strictly increasing at integer arguments. In particular two input primes cannot yield the same integer endpoint. We have $0<D(p)\le\sqrt2$. If $r=A(p)$ and $r^+$ is the next prime after $r$, then $r<T(p)\le r^+$, so $D(p)\le\sqrt{r^+}-\sqrt r$. Since $r\ge p$, the vanishing of consecutive prime square-root gaps implies Shevelev's ordinary limit. [Related conjecture A079296](https://oeis.org/A079296)

## The Cesàro bound from the sum of squared prime gaps

Group $p\in[X,2X)$ by $r=A(p)$, writing $g=r^+-r$. The distinct integer endpoints $U(p)$ in one group lie in $[r,r^+)$, so there are at most $g$ of them. For each member,
$$
D(p)=\frac{T(p)-r}{\sqrt{T(p)}+\sqrt r}\le\frac{g}{\sqrt X}.
$$
For large $X$, all such $r$ belong to $[X,3X]$. Summing, and applying Julia Stadlmann's bound for the sum of squared prime gaps, gives
$$
\sum_{X\le p<2X}D(p)\le X^{-1/2}\sum_{r\le3X}(r^+-r)^2
\ll_\eta X^{0.73+\eta}.
$$
The sum on the right runs over primes. Dyadic summation and $\pi(x)\asymp x/\log x$ give the asserted mean bound, absorbing the logarithm in $x^\varepsilon$. Taking $x=p_N$ yields the Cesàro limit on the original indices. [J. Stadlmann, *On the mean square gap between primes*](https://arxiv.org/abs/2212.10867)

## Short intervals at distinct translated endpoints

Fix $\theta=2/43+\varepsilon<1/2$. For $X\le p<2X$ take the same integer shift $H=\lceil(3X)^\theta\rceil+1$ and put $m(p)=U(p)-H$. For large $X$ these are distinct integers in $[X/2,3X]$ and $m(p)>p$, because $T(p)-p\asymp\sqrt X$. Since $m(p)^\theta<H$, any prime in $[m(p),m(p)+m(p)^\theta]$ lies below $T(p)$ and above $p$. At these endpoints $T(p)-A(p)<H+1$, giving $D(p)\ll X^{\theta-1/2}$. Runbo Li's Theorem 1.1, applied on a bounded number of dyadic intervals, gives the claimed exception count even after restricting to the distinct $m(p)$. Taking $B>2$, dyadic summation gives $o(\pi(x))$ exceptional input primes up to $x$. [R. Li, *Primes in almost all short intervals*, Theorem 1.1](https://arxiv.org/html/2407.05651v6#S1.Thmtheorem1)

For the polynomial exceptional-set bound, a deficit exceeding $2X^{-1/20}$ requires $g\ge T(p)-r>2X^{0.45}$. Split $r\in[X,3X]$ between $[Y,2Y]$ with $Y=X,2X$. In either interval this implies $g\ge Y^{0.45}$. Each gap contains at most $g$ of our integer endpoints. Olli Järviniemi's bound for the sum of the lengths of such gaps gives $O_\eta(X^{0.63+\eta})$ exceptional input primes. [O. Järviniemi, *On large differences between consecutive primes*](https://arxiv.org/abs/2212.10965)

## What Lean and the numerical check cover

The project checker accepted the reduction in `Reduction.lean` and the complete proof of its arithmetic hypothesis in `FactorStep.lean`. The reduction proves that prime coverage within $o(\sqrt p)$ below $T(p)$ is necessary and sufficient. It also proves the implication from vanishing consecutive prime square-root gaps. The analytic estimates above use the cited papers in their published mathematical form.

The accompanying Python script checks the integer cutoff directly against the original perfect-square test on 2,023,130 prime pairs with $3\le p\le10,000$ and $p\le q\le20,000$. For example, $p=1009$ gives $U=1100$ and $A(p)=1097$. For $p=101$, the endpoint $U=131$ is itself prime and is included.
