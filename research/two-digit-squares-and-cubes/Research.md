# A202940 when the square uses at most two digits

Exactly twelve positive integers with a nonzero units digit have a square with at most two distinct decimal digits and a cube with at most three. They are **1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 15 and 173**. The bound on the square is the additional hypothesis here. The A202940 conjecture for arbitrary squares remains open. [Original conjecture](https://oeis.org/A202940)

Fourteen-place suffix lifting exhausts all large candidates. The surviving patterns either force a fourth cube digit at the first quadratic correction or force leading digit ranges for the square and cube that contradict the identity $(x^2)^3=(x^3)^2$. This argument uses upper bounds on the cardinalities throughout. For the finitely many smaller candidates, testing those same upper bounds gives the twelve roots above. [Detailed proof of the digit obstructions](https://github.com/diptobiswas/open-math-agents/blob/4bc64d1f098fc3e5cd21daf6a3bc33805f919082/research/two-power-digits/Research.md) · [Independent verifier](verify.py)

The reduction separates this complete classification from the unresolved case with three or more distinct digits in the square. The proof of the first step is included alongside it. [Reduction](Split.lean) · [Lean proof of H1](Step.lean)

To run the finite certificate independently, use `python3 verify.py`.
