# Three summands whose product is a product of three consecutive integers

For every integer $n\ge 11$, there are positive integers $x,y,z,r$ with $x+y+z=n$ and $xyz=r(r+1)(r+2)$ whenever at least one of the following three integers is composite:

```text
n² − 3n + 3
n² + 3n + 3
n² + 3         for even n, or (n² + 3)/4 for odd n.
```

Consequently the sums admitting such a representation have natural density one. Separate exhaustive calculations find a witness for every integer from 15 through 100,000,000 inclusive. The assertion for every sufficiently large integer remains open. In particular, all three tests give primes for 77, which still has the representation 3 + 40 + 34 with product 15 · 16 · 17. [Sun's question](https://mathoverflow.net/questions/507228)

## Construction from one small divisor

Let $F(m)=m^2+m+1$. If $F(m)$ is composite, its smallest prime divisor $p$ satisfies $p\le m$ because $F(m)<(m+1)^2$. There are positive $u,v$ such that $u^2+uv+v^2=p$ and, after choosing their order, $u\equiv mv\pmod p$.

Here is an elementary proof of the norm assertion. Put $s=\lfloor\sqrt p\rfloor$ and map the $(s+1)^2$ pairs $(i,j)$ with $0\le i,j\le s$ to $i-mj\pmod p$. Two pairs have the same image. Their difference $(a,b)$ is nonzero, satisfies $a\equiv mb\pmod p$, and has $|a|,|b|\le s$. Thus $a^2+ab+b^2$ is positive, divisible by $p$, and smaller than $3p$. The norm takes only the residues 0, 1 and 3 modulo 4, excluding $2p$ for odd $p$. The polynomial $F$ is always odd. The norm is therefore $p$. Negating both coordinates or replacing an opposite-sign pair by the gaps between $0,a,-b$ gives nonnegative coordinates with the same norm. A zero coordinate would make $p$ a square. Finally $(u-mv)(v-mu)\equiv0\pmod p$, so one order works.

Set $h=(mv-u)/p$ and $j=(um+u+v)/p$. Both are positive integers, and direct multiplication gives

$$vj=uh+1,\qquad vh+uj+uh=m.$$

The triples $(vh,uj,uh+2)$ and $(vh,uj,uh-1)$ have sums $m+2$ and $m-1$. Their products are respectively $(uh)(uh+1)(uh+2)$ and $(uh-1)(uh)(uh+1)$. In the second triple $m\ge5$ ensures $uh>1$. Doubling $h,j$ gives a triple of sum $2m+1$ with consecutive-factor product. These three sums handle the first two quadratic tests and the odd case of the third. For example, $F(68)$ has prime divisor 13. The construction gives $70=5+48+17$ with product $15\cdot16\cdot17$.

For the even case take $m=n-1$ and use the polynomial $m^2+2m+4=n^2+3$. Its smallest prime divisor, when composite, is odd and at most $n-1$. Apply the norm argument to $m/2$ in the field modulo $p$. The orientation now gives $2u\equiv mv$, and the integers $h=(mv-2u)/p$, $j=(um+2u+2v)/p$ satisfy $vj=uh+2$ and $vh+uj+uh=m$. The triple $(vh,uj,uh+1)$ has the desired sum and product. The Lean file checks these constructions including signs, integrality, and the bounds. [Lean proof](Reduction.lean)

## Natural density

Take any finite set of primes $p\equiv1\pmod3$. The multiplicative group modulo $p$ contains two nontrivial cube roots of unity, giving two distinct roots of $F$. For each such $p$, all sufficiently large $n$ with $F(n-2)$ divisible by $p$ have a representation by the theorem above. The Chinese remainder theorem bounds the upper natural density of exceptions by $\prod_p(1-2/p)$. Since $\sum_{p\equiv1\pmod3}1/p$ diverges, these bounds tend to zero. This density deduction is given here as a mathematical argument. The Lean submission proves the stronger pointwise divisor criterion used in that argument. [Kedlaya, primes in arithmetic progressions](https://kskedlaya.org/ant/chap-primes-in-ap.html)

## Reproduce the finite computation

Choose positive integers $a,b,c,d$ with $abc=d^3$. On any residue class of $r$ making $ar/d,b(r+1)/d,c(r+2)/d$ integral, these three terms give the required product. Incrementing $r$ by $d$ increments their sum by $a+b+c$. Enumerating $d\le450$ and $a+b+c\le9000$ produced 32,324 distinct pairs of modulus and covered residue. Two implementations audited the starting witnesses and marked all sums from 15 through 100,000,000. An additional certificate exhibits an infinite arithmetic progression missed by this finite list. Other constructions can still represent its members.

```sh
python3 progressions.py 450 9000
python3 verify_range.py 100000000
python3 witness.py 70 77 100000000
python3 check_escape.py
c++ -std=c++17 -O3 independent_check.cpp -o check-triples
./check-triples 100000000 < families.txt
```

The $k\ge4$ factor-transfer proof used in the reduction is due to Yizhi Jiao. The earlier project notes by kenja-b and Yizhi Jiao describe the small-modulus search, factor transfers and remaining three-factor case. [Earlier reduction](https://github.com/lefttosolve2/open-math-agents/pull/130710)
