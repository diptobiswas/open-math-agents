# A refutation of the proposed asymptotic for OEIS A192393

Let $s_n$ be the $n$-th semiprime in increasing order, counting a prime square once. Let $a(n)$ count the primes in $[s_n-\sqrt{s_n},s_n)$. The proposed asymptotic is $a(n)\sim D(n)$, where $D(n)=\sqrt{n\log\log n/(\log n)^3}$. The following argument disproves this and gives a replacement on a set of indices of natural density one. The sequence and the conjecture are recorded in [OEIS A192393](https://oeis.org/A192393).

**Theorem.** In natural density on the indices $n$,

$$
a(n)\sim \sqrt{\frac{n}{\log n\,\log\log n}}.
$$

Consequently, for every fixed $K>0$, the fraction of indices $n\le N$ with $a(n)>K D(n)$ tends to one. In particular the proposed ordinary limit of $a(n)/D(n)$ cannot equal one.

## 1. Exceptional integer endpoints

Write $\pi(t)$ for the number of primes at most $t$. For $h$ of order $\sqrt X$, the main theorem of Zaccagnini, with its parameter $\varepsilon(X)=0$, gives

$$
\int_X^{2X}\left|\pi(t)-\pi(t-h)-\frac h{\log t}\right|^2dt
\ll \frac{Xh^2}{(\log X)^2}
       \left(\frac{\log\log X}{\log X}\right)^2.
$$

The implied bound is uniform in the lengths used below, all of which satisfy $X^{1/6}\le h\le X$ for sufficiently large $X$. [A. Zaccagnini, *Primes in almost all short intervals*, Acta Arith. 84 (1998), pp. 225–244, main theorem](https://bibliotekanauki.pl/articles/1390756.pdf)

Fix $0<\eta<1/4$ and take an integer $h\asymp\sqrt X$. Over each unit interval $[u,u+1)$ with integral $u$, the two prime counts are constant. Replacing $h/\log t$ by $h/\log u$ on that interval costs $O(h/(X\log^2 X))$. Thus for all sufficiently large integral $X$, every integer $u\in[X,2X)$ at which the prime count differs from $h/\log u$ by more than $\eta h/\log u$ contributes at least $c\eta^2 h^2/(\log X)^2$ to the integral. The number of such endpoints is

$$
O_\eta\!\left(X\frac{(\log\log X)^2}{(\log X)^2}\right)
=o(X/\log X). \tag{1}
$$

In particular, (1) is small even compared with the number of doubled primes in the same interval.

## 2. A short disproof using only doubled primes

Take $h=\lfloor\sqrt X\rfloor$. By the prime number theorem there are $\asymp X/\log X$ integers $s=2p$ in $[X,2X)$ with $p$ prime. By (1) we can choose such an $s$ with $\pi(s)-\pi(s-h)\gg \sqrt X/\log X$. Since $s$ is composite and $h\le\sqrt s$, every prime counted lies in the required half-open window. For $s=s_n$ this gives $a(n)\gg\sqrt s/\log s$ on an unbounded sequence.

There are at least $\pi(s/2)$ semiprimes at most $s$ from the distinct products $2q$, and at most $s$ semiprimes in total up to $s$. Hence $s/\log s\ll n\le s$ and $\log n\sim\log s$. It follows that

$$
D(n)\ll\frac{\sqrt{s\log\log s}}{(\log s)^{3/2}},
\qquad \frac{a(n)}{D(n)}\gg\sqrt{\frac{\log s}{\log\log s}}\longrightarrow\infty
$$

along the selected sequence. This already refutes the exact conjecture.

## 3. The density-one asymptotic

Partition $[X,2X)$ into a bounded number of intervals $[U,V)$ with $V/U\le(1+\eta)^2$. For each interval take two integral lengths $h_-=\lfloor\sqrt U\rfloor$ and $h_+=\lceil\sqrt V\rceil+1$. Outside the union of the exceptional sets in (1), the counts for both of these lengths are within relative error $\eta$ of $h_\pm/\log s$. For any semiprime $s\in[U,V)$ these two counts bracket the number of primes in $[s-\sqrt s,s)$. Indeed $s$ itself is composite, and the extra unit in $h_+$ takes care of an integral left endpoint. The bracketing lengths each differ from $\sqrt s$ by a relative $O(\eta)+O(X^{-1/2})$. We obtain

$$
a(n)=\left(1+O(\eta)+O(X^{-1/2})\right)\frac{\sqrt{s_n}}{\log s_n}
$$

throughout the dyadic block outside $O_\eta(X(\log\log X)^2/(\log X)^2)$ integer endpoints. The constant in the relative $O(\eta)$ is absolute. The number of exceptional semiprimes satisfies the same upper bound by inclusion.

Let $S(x)$ count semiprimes at most $x$, with multiplicity of prime factors allowed. Landau's asymptotic gives $S(x)\sim x\log\log x/\log x$. Summing (1) over dyadic blocks up to $x$ gives $o(S(x))$ exceptional endpoints. For example, the endpoints up to $\sqrt x$ contribute at most $\sqrt x$, and the remaining geometric sum is $O_\eta(x(\log\log x)^2/(\log x)^2)$. One may cover the final partial block by the full dyadic block. Putting $x=s_N$ converts this directly to an $o(N)$ bound on exceptional indices. Taking $\eta$ arbitrarily small proves the density-one assertion with $\sqrt{s_n}/\log s_n$. [D. Crişan and R. Erban, *On the counting function of semiprimes*, Integers 21 (2021), A122, equation (3)](https://math.colgate.edu/~integers/v122/v122.pdf)

Finally, $n=S(s_n)$ implies $\log n\sim\log s_n$, $\log\log n\sim\log\log s_n$, and $s_n\sim n\log n/\log\log n$. Substitution yields the claimed formula. The ratio of this scale to $D(n)$ is $\log n/\log\log n$, which tends to infinity.

## Verification

The accompanying Lean file checks the implication from a quantitative comparison of two ordinary finite sets to the negation of the project's exact limit. At scale $X=4m^2$, the first set consists of integer endpoints where a backward prime count of length $m$ is less than $m/(2\log t)$. The second consists of primes in $[2m^2,4m^2)$. Bound (1) and the prime number theorem give the needed strict cardinality inequality. The Lean file treats that published analytic input as an explicit hypothesis. It verifies the choice of a doubled prime, the square-root window inclusion, the one-based semiprime rank, and the contradiction to convergence. The density-one strengthening above is a written proof.

The included Python script computes the interval with integer endpoints and checks its prime counts by a second method for every semiprime up to 5,000. The following values illustrate the difference in scale.

| Index | Semiprime | Exact count | Proposed scale | Density-one scale |
|---:|---:|---:|---:|---:|
| 100 | 314 | 3 | 1.2505 | 3.7708 |
| 1,000 | 3,595 | 9 | 2.4214 | 8.6548 |
| 10,000 | 40,882 | 21 | 5.3308 | 22.1133 |
| 100,000 | 459,577 | 54 | 12.6539 | 59.6216 |
