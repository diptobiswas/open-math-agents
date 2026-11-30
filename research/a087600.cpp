// Exhaustive descending search for a term of A087600 with 20 to 25 digits.
// Build with clang++ -O3 -std=c++17 a087600.cpp -o a087600
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>

using Word = std::uint64_t;
using Wide = __uint128_t;
constexpr Word group = 100000;
constexpr Word split = group * group;

struct Digits {
    Word internal, first, last;
};
std::array<Digits, group> blocks;

Word distance(Word a, Word b) { return a < b ? b-a : a-b; }

Digits five_digits(Word value) {
    const Word last = value % 10;
    Word result = 0;
    for (Word place = 1; place < 10000; place *= 10) {
        result += place * distance(value % 10, value / 10 % 10);
        value /= 10;
    }
    return {result, value, last};
}

Wide differences(Word high, Word low) {
    // A twenty-digit input has two complete ten-digit halves. Longer inputs
    // have an additional leading block. Only that block can have fewer than five digits.
    const Word top = high / split;
    auto a = blocks[high/group % group], b = blocks[high % group];
    auto c = blocks[low/group], d = blocks[low % group];
    Word upper = a.internal*group + distance(a.last,b.first)*10000 + b.internal;
    if (top) {
        Word leading = 0, value = top;
        for (Word place = 1; value >= 10; place *= 10, value /= 10)
            leading += place * distance(value % 10, value/10 % 10);
        upper += leading*split + distance(top % 10, a.first)*1000000000;
    }
    Word lower = distance(b.last,c.first)*1000000000 + c.internal*group
               + distance(c.last,d.first)*10000 + d.internal;
    return Wide(upper)*split + lower;
}

Word integer_sqrt(Wide n) {
    Word r = static_cast<Word>(std::sqrt(static_cast<double>(n)));
    while (Wide(r)*r > n) --r;
    while (Wide(r+1)*(r+1) <= n) ++r;
    return r;
}

std::string decimal(Wide n) {
    std::string result;
    do {
        result.push_back(char('0' + n % 10));
        n /= 10;
    } while (n);
    std::reverse(result.begin(), result.end());
    return result;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const unsigned digits = std::stoul(argv[1]);
    if (digits < 20 || digits > 25) return 2;
    for (Word i = 0; i < group; ++i) blocks[i] = five_digits(i);
    Wide limit = 1;
    for (unsigned i = 0; i < digits; ++i) limit *= 10;
    const Word first = (integer_sqrt(8*(limit/10-1)+1)-1)/2+1;
    const Word last = (integer_sqrt(8*(limit-1)+1)-1)/2;
    const Wide top = Wide(last)*(last+1)/2;
    Word high = top/split, low = top%split;

    for (Word k = last; k >= first; --k) {
        const Wide delta = differences(high, low);
        const Wide test = 8*delta+1;
        const Word root = integer_sqrt(test);
        if (Wide(root)*root == test) {
            std::cout << digits << " " << k << " " << decimal(Wide(high)*split+low)
                      << " " << decimal(delta) << " " << (root-1)/2 << "\n";
            return 0;
        }
        // Move from T_k to T_(k-1) using T_k - k.
        const Word rem = k % split;
        high -= k/split + (low < rem);
        low = low < rem ? low + split - rem : low - rem;
    }
    std::cout << digits << " no witness\n";
    return 0;
}
