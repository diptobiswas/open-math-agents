# A finite positivity certificate for A337247

The [formal proof](A337247Positivity.lean) establishes $a_n>0$ for every $n>1$ in [Sun's A337247](https://oeis.org/A337247). Its inputs are the defining finite sum, an explicit telescoping identity, and exact arithmetic through index 17.

Let $b_n$ denote the signed inner sum and put
$$
 f(n,j)=\frac{(-1)^j20^{n-j}(n+2j)!}{(n-j)!(j!)^3},\qquad b_n=\sum_{j=0}^n f(n,j).
$$
Use $f(n,j)=0$ for $j>n$. For $n\ge2$, the five coefficients
$$
\begin{aligned}
c_0(n)&=-3(n+1)(n+2)^2,\\
c_1(n)&=(n+1)(99n^2+257n+200),\\
c_2(n)&=-40(2n+1)(45n^2+96n+67),\\
c_3(n)&=8000(3n^3+7n-2),\\
c_4(n)&=320000(n-1)^2
\end{aligned}
$$
satisfy $\sum_{i=0}^4 c_i(n)b_{n+2-i}=0$. The identity has a short certificate. Set $N=n+2$, $d=N+2j$, and define
$$
 G(j)=\frac{j^3(Aj+B)}{d(d-1)(d-2)(d-3)} f(N,j),
$$
where $A=6(27n^3+99n^2+141n+61)$ and $B=3(27n^4+99n^3+69n^2-83n-64)$. The factorial ratios give
$$
 \sum_{i=0}^4 c_i(n) f(n+2-i,j)=G(j+1)-G(j).
$$
One can verify this identity by clearing denominators. Summing over $0\le j\le N$ proves the recurrence since $G(0)=G(N+1)=0$.

## The growth estimate

Write $d(n)=-c_0(n)$ and $c_5=0$. Substituting the recurrence at $n$ into the one at $n+1$ expresses $d(n)d(n+1)b_{n+3}$ as a linear combination of $b_{n+1},b_n,b_{n-1},b_{n-2}$. Their coefficients are
$$
 w_i(n)=c_1(n+1)c_{i+1}(n)+d(n)c_{i+2}(n+1),\qquad 0\le i\le3.
$$
For $n\ge2$ the signs are $-,-,+,+$, and
$$
 \sum_{i=0}^3 |w_i(n)|36^{3-i}\le d(n)d(n+1)36^5.
$$
Both claims follow by substituting $n=m+2$. The four sign-corrected coefficient polynomials and the difference between right and left have nonnegative coefficients in $m$. The formal proof gives their Horner expansions and verifies the polynomial identities.

Evaluation at $13\le k\le17$ gives $150|b_k|\le36^k$. The two-step recurrence, triangle inequality and displayed coefficient bound propagate this estimate to every $k\ge13$.

## Positivity

Scale the defining sum by its positive factor and write
$$
 S_n=\sum_{k<n}(4k+1)\binom{2k}{k} b_k/160^k,\qquad E_n=(40n+370)(9/10)^n/150.
$$
For $k\ge13$, the bound on $b_k$ and $\binom{2k}{k}\le4^k$ give $S_{k+1}-S_k\ge -(4k+1)(9/10)^k/150=E_{k+1}-E_k$. Exact evaluation gives $S_1,\ldots,S_{13}>0$ and $S_{13}>E_{13}$. Induction now yields $S_n>E_n>0$ for all $n\ge13$. Since $a_n=160^{n-1}S_n/(n\binom{2n}{n})$ for $n\ge1$, this proves positivity at every requested index. General integrality at odd primes remains a separate arithmetic question.
