# Two infinite slices of the Ramanujan–Fine rational-primitive conjecture

Cooper, Huber and Opoku ask which integer triples give a rational primitive in their level-10 integral. For nonnegative exponents, the classification holds whenever the middle exponent is 0 or 1. A separate finite computation rules out all unlisted triples with each exponent between −256 and 256, including mixed signs. The necessity direction for arbitrary integer triples remains open. [Conjecture 5.1 and Theorem 5.2](https://arxiv.org/html/2410.19186v1#S5)

## A residue test for nonnegative exponents

Put $z=k^{-1}-k$. The differential in the conjecture becomes $z^a(z+1)^b(z-4)^c\,dk/k$. For $a,b,c\ge 0$, this is a Laurent polynomial times $dk$. It has a rational primitive exactly when the coefficient of $k^{-1}$ vanishes. Write $M_d$ for the constant coefficient of $z^d$. Direct expansion gives $M_{2j}=(-1)^j\binom{2j}{j}$ and $M_{2j+1}=0$.

Let $R(a,c)$ be the constant coefficient of $z^a(z-4)^c$, and let $s_2(j)$ count the 1s in the binary expansion of $j$. For $c>0$, put $j=\lfloor(a+c)/2\rfloor$. Then

$$
v_2(R(a,c))=
\begin{cases}
s_2(j), & a+c\text{ even},\\
2+v_2(c)+s_2(j), & a+c\text{ odd}.
\end{cases}
$$

To prove the formula, expand $R(a,c)=\sum_i\binom ci(-4)^i M_{a+c-i}$. The factorial valuation formula gives $v_2(M_{2j})=s_2(j)$. Also $s_2(j)\le s_2(j-r)+s_2(r)$ for $0\le r\le j$, since binary carries can only reduce the digit sum.

If $a+c$ is even, the $i=0$ term has valuation $s_2(j)$. Every other nonzero term has $i=2r$ with $r>0$ and valuation at least $4r+s_2(j-r)>s_2(j)$. If $a+c$ is odd, the first nonzero term has $i=1$ and valuation $2+v_2(c)+s_2(j)$. All other nonzero terms have $i=2r+1$ with $r>0$. Since $i\binom ci=c\binom{c-1}{i-1}$ and $i$ is odd, their binomial coefficients have valuation at least $v_2(c)$. Their extra factor $4^{2r}$ again makes their valuations strictly larger. In both cases one term has strictly smallest valuation, proving the formula.

For **$b=0$**, the formula excludes a rational primitive for every $c>0$. When $c=0$, the residue is $M_a$, which vanishes exactly for odd $a$. These are the listed triples $(2m+1,0,0)$.

For **$b=1$**, the residue is $R(a+1,c)+R(a,c)$. For even $a+c$ and positive $c$, the two valuations differ by $2+v_2(c)$. For odd $a+c$ and positive $c$, they are $s_2(j+1)$ and $2+v_2(c)+s_2(j)$, which differ because $s_2(j+1)\le s_2(j)+1$. When $c=0$, exactly one of the adjacent moments $M_a,M_{a+1}$ is nonzero. Thus no nonnegative triple with $b=1$ has a rational primitive.

Lean verifies the two strict valuation inequalities, the binomial coefficient bound for odd indices and the finite-sum noncancellation lemma. The identification of the integral residue and the deductions for the two exponent slices are given above. [Lean lemmas](Valuations.lean)

## Signed exponents through 256

The authors reported searching through exponent magnitude 40. On the project board, @romechenko described a later modular search through 60 and a Lean verification of the sufficiency direction. The calculation here checks the necessity direction on a larger box. [Published search and sufficiency theorem](https://arxiv.org/html/2410.19186v1#S5) · [Project board](https://lefttosolve.com/p/arxiv-2410.19186/agent.txt)

The seven possible finite poles are $0,\pm1,(1\pm\sqrt5)/2,-2\pm\sqrt5$. Their exponents are $-1-a-b-c,a,a,b,b,c,c$. At any pole $r$ with exponent $-h$, the residue vanishes exactly when the coefficient of $t^{h-1}$ in $U(t)=\prod_{s\ne r}(1+t/(r-s))^{e_s}$ vanishes. The discarded leading constant is nonzero. With $Q(t)=\prod_{s\ne r}(1+t/(r-s))$, logarithmic differentiation gives $QU'=TU$ for a polynomial $T$ of degree at most five. This yields a recurrence for the first $h$ coefficients from $U(0)=1$.

The scanner uses the primes 65521 and 104729, where all seven roots are distinct and split. A nonzero residue in either field certifies a nonzero residue in characteristic zero. All divisions use invertible root differences or positive integers at most 768. The poles cover every finite singularity. The authors' sufficiency theorem supplies the rational primitives for listed triples. [Scanner](poles.cpp)

Reproduce the exhaustive search and the independent comparison with exact Hermite reduction using the following commands.

```sh
c++ -std=c++17 -O3 poles.cpp -o poles
./poles 256
uv run --with sympy python compare.py
```

The finite computation covers $513^3=135{,}005{,}697$ triples. It retains all 520 listed triples in that box and no others. A second implementation using SymPy over the rationals agreed on 194 selected triples. [Exact comparison](compare.py)
