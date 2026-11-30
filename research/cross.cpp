#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using Integer = std::uint64_t;
struct Root { unsigned prime; unsigned index; };
int main() {
    constexpr Integer bound = 9000000000ULL, width = 1000000;
    constexpr unsigned largestPrime = 3000;
    std::vector<Root> roots;
    for (unsigned p = 7; p <= largestPrime; p += 2) {
        bool prime = true;
        for (unsigned d = 3; d*d <= p; d += 2) if (p % d == 0) { prime = false; break; }
        if (!prime) continue;
        for (unsigned index = 0; index < p; ++index) {
            Integer r = (30*index+1) % p, q = (2*r+p-1) % p;
            Integer square = q*q%p, cube = square*q%p;
            if (r == 0 || q == 0 || (square+p-q+1)%p == 0 || cube == 2)
                roots.push_back({p,index});
        }
    }
    for (Integer r = 31; r <= largestPrime; r += 30) std::cout << r << '\n';
    const Integer end = (bound-1)/30+1;
    for (Integer lo = (largestPrime-1)/30+1; lo < end; lo += width) {
        Integer size = std::min(width,end-lo);
        std::vector<bool> keep(size,true);
        for (Root root : roots) {
            auto p = root.prime;
            for (Integer k = (root.index+p-lo%p)%p; k < size; k += p) keep[k] = false;
        }
        for (Integer k = 0; k < size; ++k) if (keep[k]) std::cout << 30*(lo+k)+1 << '\n';
    }
}
