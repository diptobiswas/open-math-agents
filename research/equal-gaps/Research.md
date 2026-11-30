# Equal gaps above a square and a cube

For a positive integer $k$, let $a=\lceil k^{2/3}\rceil$ and $b=\lceil k^{3/2}\rceil$. The defining condition is $a^3-k^2=b^2-k^3$. Every sixth power satisfies it, since both differences vanish. The conjectured sequence also includes 68 and 120. [OEIS A070931](https://oeis.org/A070931)

An exact exhaustive sieve found **48 solutions through 10,000,000,000**, namely the 46 positive sixth powers in that interval and the two known exceptions. Their nonzero gaps are $17^3-68^2=561^2-68^3=289$ and $25^3-120^2=1315^2-120^3=1225$. The fifth, sixth and all later terms predicted by Colin Barker's generating function are sixth powers. The existence of any further exception is open.

## An unconditional counting bound

The number of qualifying integers up to $X$ is $O(X^{5/6})$. In particular the set has density zero. To prove this, restrict to a dyadic interval $N\le k<2N$. Since $a\le k^{2/3}+1$, the common gap is at most $3k^{4/3}+3k^{2/3}+1$. Dividing by $b+k^{3/2}$ gives

$$0\le b-k^{3/2}\ll N^{-1/6}.$$

Thus the fractional part of $k^{3/2}$ is confined to an arc of length $O(N^{-1/6})$ about zero on the unit circle. This includes integer values of $k^{3/2}$. For $f(t)=h t^{3/2}$ the absolute value of $f''(t)$ on this interval lies between constant multiples of $hN^{-1/2}$. Van der Corput's second derivative estimate gives

$$\left|\sum_{N\le k<2N}\exp(2\pi i h k^{3/2})\right|\ll N^{3/4}h^{1/2}+N^{1/4}h^{-1/2}.$$

Erdős–Turán bounds the discrepancy in the unnormalized count in any arc by $O(N/H+N^{3/4}\sqrt H+N^{1/4})$. Choosing $H=\lfloor N^{1/6}\rfloor$ and adding the expected arc count $O(N^{5/6})$ gives the claimed dyadic bound. Summing the geometric series over dyadic intervals proves the global estimate. This analytic argument is separate from the Lean proofs below. [Olivier Robert, second derivative test](https://perso.univ-st-etienne.fr/rool6510/robert-2015-indag.pdf) · [Erdős–Turán discrepancy inequality, Theorem 4.2](https://brandonhanson.github.io/Fourier_minicourse.pdf)

## Exact checks

The sieve groups integers by the least $a$ with $a^3\ge k^2$. It rejects nonsquares $k^3-k^2+a^3$ using quadratic residues modulo 4032 and 715. Integer comparisons correct every estimated square root in both directions. The last comparison verifies that $b$ was the first eligible square root. A second calculation using Python integer square roots and direct cube comparisons checks the entire solution list through 150,000. [Enumerator](scan.cpp) · [Output through ten billion](scan10b.txt) · [Independent check](check.py)

```sh
c++ -O3 -std=c++17 scan.cpp -o scan
./scan 10000000000 > scan10b.txt 2> scan10b.log
python3 check.py
```

LeoPeo1310's pending reduction separates the sixth powers, the initial interval below 121 and the remaining unbounded classification. Two Lean files establish the first two of these independently. The finite proof brackets the next square and cube at each input and derives the minima in the original definitions, including negative integer roots. [Proposed reduction](https://github.com/lefttosolve2/open-math-agents/pull/117101) · [Sixth powers](Sixth.lean) · [Classification below 121](Finite.lean)
