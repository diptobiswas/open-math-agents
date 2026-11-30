# Fixed points in the first 25 million terms of A372975

The last fixed point through index 25,000,000 is 2627. The full list in this range is 1, 2, 22, 26, 36, 38, 1991, 2023, 2159, 2189 and 2627. All 10,000 published terms matched individually. The largest generated term was 38,247,333. Whether another fixed point occurs later remains open. [OEIS entry and conjecture](https://oeis.org/A372975)

Given a previous term with w distinct prime factors, every admissible successor is an unused multiple of at least one of those primes and has a different number of distinct prime factors. The program scans the multiples of each such prime in increasing order and takes the smallest admissible candidate across the scans. For a fixed prime and w, previously rejected multiples remain ineligible. This allows later searches to resume from the last position inspected. The program stops if it cannot certify the next term within the sieve limit. [Search code](scan.cpp)

To reproduce, download Scott R. Shannon's table, compile with C++17 and run the scanner.

```sh
curl -fsSL https://oeis.org/A372975/b372975.txt -o bfile
c++ -O3 -std=c++17 scan.cpp -o scan
./scan 25000000 42000000
```

The output should finish with `terms 25000000 reference 10000 last_fixed 2627 max 38247333`.
