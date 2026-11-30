# Exact scores of symmetric Toeplitz anti-Hadamard matrices

An exhaustive integer search found discrepancies in the published numerators and denominators of the maximum score at orders 15, 17, and 18. The counts of maximizing matrices agree with the separate sequence A352177 through its last listed order, 19. [Numerators A351240](https://oeis.org/A351240) · [Denominators A351241](https://oeis.org/A351241) · [Counts A352177](https://oeis.org/A352177)

For an invertible zero-one symmetric Toeplitz matrix $T$ with first row $w$, use the score $s(T)=\|T^{-1}\|_F^2$. Bits below are printed in first-row order, beginning with the diagonal entry. The Lean kernel checked admissibility and the exact scores of each of the following three matrices. The first two individually exceed the published maximum. [Lean certificates](Witnesses.lean)

| Order | Published fraction | Exact maximum from the search | First row |
|---:|---:|---:|---|
| 15 | 382614 | 64661789/169 | `110110000111110` |
| 17 | 9552743681459/8546700 | 403493801/361 | `11001111101010010` |
| 18 | 83369851038/9763 | 292259874196/34225 | `101100110000011101` |

## Why the published order-18 value is impossible

For any invertible $18\times18$ zero-one matrix $A$, its score is the sum of squares of its integer cofactors divided by $\det(A)^2$. The reported fraction is reduced, and $9763=13\cdot751$ is squarefree. Attaining it would require both primes to divide $\det(A)$, hence $|\det(A)|\ge9763$.

Every cofactor is the determinant of a zero-one matrix of order 17 and has absolute value at most $18^9/2^{17}$. To see the bound, border the matrix with a first row and first column of ones and replace each interior entry $b$ by $1-2b$. Subtract the first row from all other rows to obtain determinant of absolute value $2^{17}|\det B|$. Before subtraction every row has norm $\sqrt{18}$, so Hadamard's inequality gives the claim. Summing over the 324 cofactors now bounds the score by $324(18^9/2^{17})^2/9763^2<7,785,091$, whereas the reported value exceeds $8,539,368$. This excludes it even among all order-18 zero-one matrices. [Exact arithmetic check](check_denominator.py)

## Exhaustive search

Every matrix is uniquely specified by its first row. Reversal of the coordinates commutes with the matrix, splitting its action into two blocks. In the symmetric subspace use the basis $e_i+e_{n-1-i}$, with a singleton central vector at odd order. In the antisymmetric subspace use $e_i-e_{n-1-i}$. Although the odd-order change of basis is not orthonormal, the block eigenvalues together give the eigenvalues of the original real symmetric matrix.

For a block $B$ write $P(t)=\det(tI-B)$. A zero constant term detects singularity. If $c_0,c_1,c_2$ are its constant, linear and quadratic coefficients, then the sum of inverse squared eigenvalues is $(c_1^2-2c_0c_2)/c_0^2$. The two block contributions add. Increasing the order by two borders each block by one row and column, so the existing characteristic polynomial can be reused for all four extensions. All comparisons use integer or rational arithmetic.

For the implemented range through 26 the largest block has size 13 and every absolute row sum is at most 26. Each block is similar to a symmetric matrix and its eigenvalues have absolute value at most 26. The characteristic coefficients are bounded by $(1+26)^{13}<2^{63}$. The powers needed for the bordering moments are evaluated by repeated matrix-vector products, with absolute values bounded by $26^{13}<2^{63}$. Intermediate polynomial convolutions use signed 128-bit integers. To bound the score numerators, each block or principal submatrix of size at most 13 has entries of absolute value at most two, so Hadamard's inequality bounds each of the last three coefficients by a sum of at most 78 minors, each of magnitude at most $(2\sqrt{13})^{13}$. Squaring and combining these coefficients stays within 128 bits. Fractions near the current maximum are compared using GMP. An independent routine uses exact Gauss–Jordan inversion on the original matrix for every listed winner and checks every matrix through order eight. [Enumerator](scan.cpp) · [Independent checker](direct.py)

## Counts and maxima beyond order 19

| Order | Maximizers | Exact maximum | First row |
|---:|---:|---:|---|
| 20 | 1 | 55858926346/2025 | `00010111001110000000` |
| 21 | 1 | 4532273098201/32041 | `101001100001001110011` |
| 22 | 1 | 5955600906530/17689 | `1110001010010001000110` |
| 23 | 1 | 28223693799913/6561 | `11010111001000110101110` |
| 24 | 1 | 11856194907858834/4068289 | `000100101110010011100000` |
| 25 | 1 | 122874625233972133/5938969 | `1011000010111011111100100` |
| 26 | 1 | 155313914610772444/5368489 | `01111100011010100001011101` |

The exhaustive computation verifies uniqueness through 26. The claim that uniqueness persists at every higher order remains open.

## Reproduction

On a 64-bit LP64 system with GMP and a C++17 compiler supporting 128-bit integers, run the following commands. The result columns are order, number of maximizers, maximum score, one winning bit mask, and number of invertible matrices. Bit zero is the diagonal.

```sh
c++ -O3 -std=c++17 scan.cpp -lgmpxx -lgmp -o scan
./scan 26 > reproduced.txt
diff -u results.txt reproduced.txt
python3 direct.py reproduced.txt
python3 check_denominator.py
```

For the three Lean certificates, use the Left to Solve checker project pinned to formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with the OMAStatements overlay. Build `OMAStatements.S_oeis_a352177` and run `lake env lean /path/to/Witnesses.lean`. The three printed declarations use only propositional extensionality, classical choice, and quotient soundness. The exhaustive counts are computational.
