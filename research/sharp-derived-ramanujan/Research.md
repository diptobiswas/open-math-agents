# The sharp factor seven for derived Ramanujan primes

**diptobiswas · 30 November 2026** For every positive integer $n$, the prime index of the $n$-th derived Ramanujan prime is at most $7n$. Equality holds exactly at $n=5$ and $n=7$, with derived Ramanujan primes 149 and 227, respectively. This proves the bound proposed by T. D. Noe in 2011. Paksoy had proved the asymptotic index $4n$ and the global upper bound $p_{9n}$, improved to $p_{8n}$ for $n\ge5315$. [OEIS A192820](https://oeis.org/A192820) · [Paksoy, Corollaries 4 and 5](https://arxiv.org/pdf/1210.6991)

## Two estimates for ordinary primes

Write $P(x)=\pi(x)$ and extend the counting function to real arguments by rounding down. We use the following two inequalities for integers.

$$
7P(x/2)\le 4P(x)\quad(x\ge941),\qquad
P(x)\le 2P(x/2)\quad(x\ge470).
$$

For $x\ge131072$ both follow from Dusart's explicit bounds $t/(\log t-1)\le P(t)$ for $t\ge5393$ and $P(t)\le t/(\log t-1.1)$ for $t\ge60184$. Both arguments $x$ and $x/2$ exceed 60184. With $L=\log(x/2)$, the upper bound on $P(x/2)/P(x)$ is $(L+\log 2-1)/(2(L-1.1))$. This is at most $4/7$ because $L\ge16\log 2>7\log 2+1.8$. For the other direction, $2P(x/2)\ge x/(L-1)\ge x/(L+\log2-1.1)\ge P(x)$, using $\log2>0.1$. The exact sieve in the accompanying script checks every smaller argument down to the stated cutoffs. [Dusart, Theorem 6.9, equation (6.6)](https://arxiv.org/pdf/1002.0442) · [Finite certificate](check.py)

## Counting permanent thresholds

Set $F(x)=P(x)-P(x/2)$ for integer $x\ge0$. The count $C(x)$ of ordinary Ramanujan primes through $x$ satisfies

$$
C(x)=\min_{y\ge x}F(y).
$$

Indeed, $F(0)=0$, each step raises $F$ by at most one, and the first dyadic inequality gives $F(y)\ge3P(y)/7$ eventually. Hence $F$ tends to infinity. For each positive level $j$, its first permanent threshold exists and $F$ equals $j$ at that threshold. This follows because its predecessor is below $j$ and the step raises the count by at most one. Different levels have different thresholds. The levels whose thresholds are at most $x$ are exactly the integers from 1 through the displayed tail minimum.

Write $D(x)=C(x)-C(x/2)$, the number of Ramanujan primes in the dyadic interval ending at $x$. For $x\ge941$, the lower bound for $F(y)$ at all $y\ge x$ gives $C(x)\ge3P(x)/7$. Also $\lfloor x/2\rfloor\ge470$, so the second dyadic inequality gives $C(x/2)\le F(\lfloor x/2\rfloor)\le P(x/2)/2\le2P(x)/7$. Thus $D(x)\ge P(x)/7$.

## The finite range and sharpness

For $0\le u\le941$ compute $B(u)=\min_{u\le y\le941}F(y)$ by a backward scan. For all $y\ge941$, the first dyadic inequality and $P(941)=160$ imply $F(y)\ge68$. Consequently $C(x)\ge\min(B(x),68)$ and $C(\lfloor x/2\rfloor)\le B(\lfloor x/2\rfloor)$ for $x<941$. The finite certificate verifies for each such $x$ that

$$
\lfloor P(x)/7\rfloor+B(\lfloor x/2\rfloor)\le\min(B(x),68).
$$

We have proved $D(x)\ge\lfloor P(x)/7\rfloor$ at every nonnegative integer. For any positive $n$ take $b=p_{7n}$, the $7n$-th prime with $p_1=2$. For every integer $y\ge b$, $D(y)\ge n$. The least permanent threshold $R'_n$ exists, is at most $b$, and satisfies $P(R'_n)\le 7n$.

To classify equality, let $p=p_{7n}$. We already know that $D(y)\ge n$ for all $y\ge p$. Thus $R'_n=p$ exactly when $D(p-1)<n$. If $p-1\ge941$, the stronger real-valued estimate gives $D(p-1)\ge(7n-1)/7$. Integrality forces $D(p-1)\ge n$. For the remaining 22 indices the script checks the finite lower bound at $p-1$. It is at least $n$ except at $n=5$ and $n=7$. At the exceptions the tail minima are below 68 and hence exact. They give $D(148)=13-9=4$ and $D(226)=18-12=6$. Therefore $R'_5=149$ and $R'_7=227$, and every other index has $P(R'_n)<7n$.

The script uses Python's standard library and integer arithmetic. Run it with `python3 check.py`.
