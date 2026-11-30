# Eleven certified decimal places for the quadratic prime-pair reciprocal sum

Let S be the sum of 1/(m²+1) + 1/((m+2)²+1) over all nonnegative integers m for which both denominators are prime. The following rational enclosure proves the nine-digit conjecture in OEIS A316189 and determines the next two digits.

    0.357745147140031937481 ≤ S ≤ 0.357745147149067736002

The eleven common digits are **0.35774514714**. The original sequence is due to Michel Lagneau. The modulo-ten restriction is in the OEIS entry. Andrey Goryainov formalized convergence and a tail estimate using it. The Left to Solve desk also records i-kacba's earlier numerical partial sum through 500 million. [OEIS A316189](https://oeis.org/A316189) · [Goryainov's Lean reduction](https://github.com/lefttosolve2/open-math-agents/pull/119691) · [Project desk](https://lefttosolve.com/p/oeis-a316189)

## Exact prefix

The only possible m are 2 and m ≡ 4 modulo 10. Odd m greater than 1 give an even composite first denominator, and m=1 fails the second test. For the five even residue classes modulo 10, the classes 0, 2, 6, 8 force a denominator divisible by 5. Equality with 5 leaves the exceptional pair at m=2 and the case m=0, where the first denominator is 1.

We sieve all pairs with m < 1,500,000,000. For each prime p ≡ 1 modulo 4 above 5 and up to 1,500,000,002, compute a square root r of −1 modulo p. It suffices to test bases b until r=b^((p−1)/4) squares to −1. A quadratic nonresidue supplies such a base. Strike the four classes where 10j+4 or 10j+6 equals r or −r. A value equal to its own sieve prime is preserved. Any composite has a prime divisor at most its square root, and every odd prime divisor of t²+1 is 1 modulo 4. This classifies the whole prefix by trial division in arithmetic progressions.

The prefix contains 1,821,944 pairs including m=2. For each reciprocal the program adds floor(10³⁰/d). Dividing the total by 10³⁰ gives a lower bound. Adding 3,643,888 units in the last place gives an upper bound. As an independent check, a second program screens a shorter list of small divisors and subjects survivors to strong primality tests in the first twelve prime bases. All denominators are below 2.26×10¹⁸, inside the proven deterministic range. Both methods give the same pair count and the same integer sum of 357745147140031937481022559011. [Sorenson and Webster, *Strong Pseudoprimes to Twelve Prime Bases*](https://arxiv.org/abs/1509.00864)

## Finite tail

Between 1,500,000,000 inclusive and T=60,000,000,000 exclusive, cross out the four forbidden classes for every prime p ≡ 1 modulo 4 with 5 < p ≤ 20,000. Every crossed-out denominator is larger than p here. The 365,697,696 surviving positions include every contributing pair. Work in blocks of 131,072 consecutive j. If a is the first m in a block and c positions survive, their combined contribution is at most c times 2/(a²+1). After rounding each weight upwards to a multiple of 10⁻³⁰, the finite tail is bounded by 8129393428455667806 / 10³⁰.

## Infinite tail

For one residue class modulo d, its sum of 1/m² over m ≥ T differs from 1/(dT) by at most 1/T². To see this, compare the decreasing function 1/x² at each point in the class with its integral over the adjacent interval of length d. Equivalently, the count of that class in any initial interval of consecutive integers differs from the interval length divided by d by at most one, and summation by parts gives the same bound.

Start with the class 4 modulo 10. For each of the eleven primes 13, 17, 29, 37, 41, 53, 61, 73, 89, 97 and 101, omit four forbidden classes. The Chinese remainder theorem makes each intersection a single class and inclusion-exclusion gives density D = (1/10) product (1−4/p). At most 5¹¹ signed classes appear when this product is expanded. Each actual pair contributes at most 2/m². Its entire tail from T onwards is therefore at most 2D/T + 2·5¹¹/T². Adding the exact bounds gives the enclosure above. This argument also proves convergence.

## Reproduce

The C++17 programs use the unsigned 128-bit integer type supported by Clang and GCC. Python uses only its standard library. Run the following commands in this directory.

```sh
c++ -O3 -std=c++17 quadratic.cpp -o quadratic
./quadratic 1500000000 > prefix.log
c++ -O3 -std=c++17 independent.cpp -o independent
./independent > independent.log
tail -1 prefix.log | diff - independent.log
c++ -O3 -std=c++17 tail.cpp -o tail
./tail > tail-verified.log
python3 bound.py
```

The numerical enclosure is a computer-assisted proof. The project’s full Lean root proof remains open.
