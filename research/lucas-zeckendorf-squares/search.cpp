#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>

using Wide = unsigned __int128;
using Word = std::uint64_t;

std::array<Wide, 187> fib;
std::array<std::array<Wide, 93>, 9> prefix;
std::array<bool,64> square64;
std::array<bool, 255> square255;
int weight, slack;
Word best, tested;

Word exact_root(Wide value) {
    Word x = static_cast<Word>(std::sqrt(static_cast<long double>(value)));
    x = static_cast<Word>((Wide(x) + value / x) / 2);
    while (Wide(x) * x > value) --x;
    while (Wide(x+1) * (x+1) <= value) ++x;
    return x;
}

// Digits have indices 2j+e(j), 1 <= j <= weight, with nondecreasing
// slack e(j). At each depth choose how many digits use that slack.
void search(int e, int assigned, Wide sum) {
    if (e == slack || assigned == weight) {
        Wide value = sum + prefix[e][weight] - prefix[e][assigned];
        if (value >= Wide(best)*best) return;
        ++tested;
        if (!square64[Word(value) % 64] || !square255[value % 255]) return;
        Word x = exact_root(value);
        if (Wide(x)*x == value) best = x;
        return;
    }
    for (int end = assigned; end <= weight; ++end)
        search(e+1, end, sum+prefix[e][end]-prefix[e][assigned]);
}

int main(int argc, char** argv) {
    int low = argc>1 ? std::atoi(argv[1]) : 13;
    int high = argc>2 ? std::atoi(argv[2]) : 88;
    if (low < 3 || high > 88 || low > high) return 1;
    fib[1]=1;
    for (int i=2; i<int(fib.size()); ++i) fib[i]=fib[i-1]+fib[i-2];
    for (int i=0;i<255;++i) {
        square64[(i*i)%64] = true;
        square255[(i*i)%255] = true;
    }
    for (weight=low; weight<=high; ++weight) {
        int index = weight + (weight%2 ? 2 : 1);
        Word cap = Word(fib[index-1]+fib[index+1]) - (weight%2);
        Wide cap_square = Wide(cap)*cap;
        // Verify the cap independently by greedy Zeckendorf decomposition.
        Wide remaining = cap_square;
        int top = 0, cap_weight = 0;
        while (fib[top+1] <= cap_square) ++top;
        for (int i=top;i>=2;--i) if (fib[i]<=remaining) {
            remaining-=fib[i];
            ++cap_weight;
        }
        if (cap_weight != weight) {
            std::cerr << "invalid cap " << weight << " " << cap << " " << cap_weight << "\n";
            return 2;
        }
        slack = top-2*weight;
        if (slack<0 || slack>=int(prefix.size())) return 3;
        for (int e=0;e<=slack;++e) for (int j=1;j<=weight;++j)
            prefix[e][j]=prefix[e][j-1]+fib[2*j+e];
        best=cap; tested=0;
        search(0,0,0);
        std::cout << weight << " " << best << " " << cap << " " << slack << " " << tested << std::endl;
    }
}
