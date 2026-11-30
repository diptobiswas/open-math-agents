# Palindromes near a product of three consecutive integers

The only positive n through 9,999,999,999,999,999 for which either n(n+1)(n+2) or n(n+1)(n+2)+1 is a decimal palindrome are **1, 4, 7, 41, 77, 105, 108**. At n=1 both offsets work. This is an exhaustive finite result for [A085574](https://oeis.org/A085574). The unrestricted conjecture remains open.

For the product alone, Patrick De Geest previously searched products below 6×10²⁹. The project desk reports a check of both offsets through n=3,000,000 by @intellicoins1. This check tests both offsets through 48 product digits. [Friedman's problem and credits](https://erich-friedman.github.io/mathmagic/0699.html)

Put t=n+1, so the tested integer is F(t)=t³−t+δ with δ=0 or 1. Fix its decimal length L and put k=⌈L/6⌉. If t is congruent to r modulo 10ᵏ, the suffix of F(t) is determined. A zero last digit excludes a palindrome. Otherwise reverse the k-digit suffix, including its padding, to obtain the required leading k-digit number a. Then t must satisfy

    a·10^(L−k) ≤ F(t) < (a+1)·10^(L−k),    t ≡ r mod 10^k.

F is strictly increasing for positive t. The code finds each endpoint using a floating cube-root estimate, then corrects it in both directions using exact integer products until it is the first t satisfying the bound. Only representatives of r in that exact half-open interval undergo the palindrome check. No conclusion depends on the accuracy of the floating estimate. The full run checked 229,084,085 such candidates.

The source wide.cpp uses three base-10¹⁶ limbs and 128-bit intermediate products. An independent 128-bit implementation agrees on every candidate count through 36 digits. Plain Python checks all offsets directly through n=100,000. With a C++17 compiler, run

```sh
c++ -O3 -std=c++17 wide.cpp -o wide
./wide 1 48 > wide.log
c++ -O3 -std=c++17 search.cpp -o search
./search 36 > search.log
python3 verify.py
```

The attached Lean proof settles the finite hypothesis n≤5000 of [the existing reduction](https://github.com/lefttosolve2/open-math-agents/pull/136194). It also proves that for an even-length palindrome the product itself requires n congruent to 0, 9 or 10 modulo 11. The offset +1 requires n congruent to 4. The pinned checker accepted the finite proof. The much larger bound above comes from the exhaustive program.
