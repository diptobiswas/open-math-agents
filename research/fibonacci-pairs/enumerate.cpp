#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>

// For each possible second coordinate keep all first coordinates, sorted and unique.
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    int limit = std::stoi(argv[1]);
    if (limit < 1 || limit > 1000000) return 2;
    std::ofstream missing(argv[2]);
    std::vector<std::vector<int>> first(limit + 1), divisors(limit + 1);
    for (int d = 2; d <= limit/d; ++d)
        for (int n = d*d; n <= limit; n += d)
            divisors[n].push_back(d);
    first[1].push_back(1);
    int missing_count = 0, last_missing = 0;
    std::uint64_t pairs = 0;
    for (int n = 1; n <= limit; ++n) {
        auto &xs = first[n];
        for (int d : divisors[n]) {
            for (int a : first[d])
                for (int c : first[n/d])
                    xs.push_back(a*c);
        }
        std::sort(xs.begin(),xs.end());
        xs.erase(std::unique(xs.begin(),xs.end()),xs.end());
        xs.shrink_to_fit();
        pairs += xs.size();
        if (xs.empty()) {
            ++missing_count;
            last_missing = n;
            missing << n << '\n';
        }
        for (int a : xs)
            if (a+n <= limit) first[a+n].push_back(n);
        if (n % 10000 == 0 || n == limit)
            std::cout << n << " pairs=" << pairs << " missing=" << missing_count
                      << " largest=" << last_missing << std::endl;
        if (pairs > 220000000) return 3;
    }
    return !missing.good();
}
