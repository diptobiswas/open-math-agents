// Exhaust all windows with right endpoint at most N, using exact division by primes.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Indices = std::vector<unsigned>;

Word value(Word n) { return n * (n - 1) / 2 + 2; }

Word modPower(Word x, Word e, Word p) {
    Word result = 1;
    while (e) {
        if (e & 1) result = result * x % p;
        x = x * x % p;
        e >>= 1;
    }
    return result;
}

// Tonelli-Shanks. The caller has already checked that x is a nonzero square mod p.
Word squareRoot(Word x, Word p) {
    Word odd = p - 1;
    unsigned m = 0;
    while (!(odd & 1)) { odd >>= 1; ++m; }
    if (m == 1) return modPower(x, (p + 1) / 4, p);
    Word z = 2;
    while (modPower(z, (p - 1) / 2, p) == 1) ++z;
    Word c = modPower(z, odd, p);
    Word t = modPower(x, odd, p);
    Word r = modPower(x, (odd + 1) / 2, p);
    while (t != 1) {
        Word power = t;
        unsigned i = 0;
        while (power != 1) { power = power * power % p; ++i; }
        Word b = modPower(c, Word(1) << (m - i - 1), p);
        r = r * b % p;
        c = b * b % p;
        t = t * c % p;
        m = i;
    }
    return r;
}

Indices indices(unsigned n) {
    unsigned limit = std::sqrt(static_cast<long double>(value(n)));
    while (Word(limit + 1) * (limit + 1) <= value(n)) ++limit;
    while (Word(limit) * limit > value(n)) --limit;
    std::vector<bool> prime(limit + 1, true), keep(n + 1, true);
    auto strike = [&](Word start, Word step, Word p) {
        for (Word j = start ? start : step; j <= n; j += step)
            if (value(j) != p) keep[j] = false;
    };
    for (Word p = 2; p <= limit; ++p) {
        if (!prime[p]) continue;
        for (Word k = p*p; k <= limit; k += p) prime[k] = false;
        if (p == 2) { strike(0,4,2); strike(1,4,2); continue; }
        Word d = (p - 15%p)%p;
        if (d && modPower(d,(p-1)/2,p) != 1) continue;
        Word root = d ? squareRoot(d,p) : 0;
        auto half = [p](Word x) { return ((x & 1) ? x+p : x)/2; };
        strike(half((1+root)%p),p,p);
        if (root) strike(half((1+p-root)%p),p,p);
    }
    Indices result;
    for (unsigned k = 1; k <= n; ++k) if (keep[k]) result.push_back(k);
    return result;
}

struct WindowSearch {
    const Indices& s;
    Word boxes = 0, pairs = 0;
    void test(unsigned i, unsigned j) {
        ++pairs;
        if (s[i+j]+1 < s[i]+s[j]) {
            std::cout << "Counterexample [" << s[i] << ", " << s[i+j]
                      << "], containing " << j+1 << " prime indices.\n";
            throw std::runtime_error("inequality failed");
        }
    }
    void search(unsigned i0, unsigned i1, unsigned j0, unsigned j1) {
        unsigned last = s.size()-1;
        if (i0 > i1 || j0 > j1 || i0 > j1 || i0+j0 > last) return;
        i1 = std::min(i1,last-j0);
        j1 = std::min(j1,last-i0);
        ++boxes;
        if (s[i0+j0]+1 >= s[i1]+s[j1]) return;
        if (Word(i1-i0+1)*(j1-j0+1) <= 2048) {
            for (unsigned i = i0; i <= i1; ++i)
                for (unsigned j = std::max(i,j0); j <= std::min(j1,last-i); ++j) test(i,j);
        } else if (i1-i0 > j1-j0) {
            unsigned mid = i0 + (i1-i0)/2;
            search(i0,mid,j0,j1); search(mid+1,i1,j0,j1);
        } else {
            unsigned mid = j0 + (j1-j0)/2;
            search(i0,i1,j0,mid); search(i0,i1,mid+1,j1);
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 2 || argc > 4) return 2;
    long long input = std::stoll(argv[1]);
    if (input < 1 || input > 100000000) return 2;
    auto s = indices(static_cast<unsigned>(input));
    if (argc >= 3 && std::string(argv[2]) != "-") {
        std::ofstream out(argv[2]);
        for (auto n : s) out << n << '\n';
        if (!out) return 3;
    }
    WindowSearch search{s};
    if (argc == 4 && std::string(argv[3]) == "direct") {
        for (unsigned i=1; i<s.size(); ++i)
            for (unsigned j=i; i+j<s.size(); ++j) search.test(i,j);
    } else if (s.size() > 1) {
        search.search(1,s.size()-1,1,s.size()-1);
    }
    std::cout << "All windows through " << input << " pass. Prime indices " << s.size()
              << ", last " << s.back() << ", rectangles " << search.boxes
              << ", individual comparisons " << search.pairs << ".\n";
}
