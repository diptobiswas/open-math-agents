# First occurrences of dense Fibonacci expansions of squares

Alex Ratushnyak asked whether the first square with exactly 2k ones in its Zeckendorf expansion has a root one greater than the first square with exactly 2k−1 ones, for every k ≥ 13. Write F₀ = 0, F₁ = 1 for the Fibonacci numbers and Lₙ = Fₙ₋₁ + Fₙ₊₁ for the Lucas numbers. The index “first” always refers to the smallest nonnegative integer root. [OEIS A182580](https://oeis.org/A182580)

## Two consecutive witnesses for every k

For every k ≥ 2, put t = L₂ₖ₊₁. The Zeckendorf expansion of t² has exactly 2k summands. The expansion of (t−1)² has exactly 2k−1. More precisely, their index sets are

- for t², the index 4k+3 together with all even indices from 4 through 4k,
- for (t−1)², the index 4k+3 together with all even indices from 2 through 4k except 2k−2 and 2k+4.

All the displayed indices are at least two, distinct and pairwise nonconsecutive. Thus it suffices to add the terms. The identities used are

    t² + 2 = F(4k+3) + F(4k+1),
    2t = F(2k−2) + F(2k+4),
    F(2) + F(4) + … + F(2h) = F(2h+1) − 1.

The first follows from Fibonacci doubling and Cassini, the second by the Fibonacci recurrence, and the third by telescoping. The first index set sums to t². In the second set, adding F₂ = 1 and removing the two terms that sum to 2t changes the sum to (t−1)². The Lean proof establishes both identities for the digit counts independently of either conjectured minimality assertion.

## Exhaustive minima through weight 88

The conjecture holds for **every 13 ≤ k ≤ 44**. Throughout this range the two first roots are exactly t−1 and t. The last pair is

| Target weight | First root |
| --- | ---: |
| 87 | 3,980,154,972,736,918,050 |
| 88 | 3,980,154,972,736,918,051 |

To see why a finite search at this scale is possible, observe that t² < F(4k+4) by the first identity. All Zeckendorf indices of a competing square are therefore at most 4k+3. List them in increasing order as i₁,…,i_w. Because i₁ ≥ 2 and each gap is at least two, their displacements eⱼ = iⱼ−2j are weakly increasing integers. At w = 2k they range from 0 to 3. At w = 2k−1 they range from 0 to 5. Conversely every such list gives a valid representation.

The search chooses how many indices use each displacement, sums the corresponding Fibonacci numbers, and checks whether the sum is a square below the current smallest root squared. It covers every smaller possible square. There are at most binomial(w+s,s) such patterns for displacement bound s, polynomial in w. For weights 25 through 88 the program tested 47,298,536 sums below the witness squares. Square residues modulo 64 and 255 filter impossible cases. An exact integer square-root correction and a final integer multiplication decide the rest.

The program reproduces the OEIS table on the overlapping weights and provides 50 further first-occurrence values, for weights 39 through 88. For example, at k = 12 the two minima are 123,651 and 167,761. This is the last observed exception to the conjecture.

## Verification and remaining problem

[Reduction.lean](Reduction.lean) proves both constructions, the bound on every possible competing index, and the original conjecture conditional on the two exclusions of smaller squares. Establishing these exclusions uniformly in k remains open. The tabulated minima are exhaustive computational results. The Lean file proves the constructions and the reduction for unbounded k.

To reproduce the table with a C++17 compiler that supports unsigned 128-bit integers, run

    c++ -O3 -std=c++17 search.cpp -o search
    ./search 3 88

[Search code](search.cpp) · [Full table](first-occurrences.txt). The five columns are target weight, first root, constructed root, maximum index displacement, and number of sums below the current best square that passed to the square test.
