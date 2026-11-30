#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

using U = std::uint64_t;
using Fraction = std::pair<U,U>;
namespace fs = std::filesystem;

// Compute on the unreduced fractions first; use an ordinary gcd after each operation.
template<class F>
void combinations(const std::vector<Fraction>& numbers, F accept) {
    for (size_t i = 0; i < numbers.size(); ++i) {
        auto [a,b] = numbers[i];
        for (size_t j = 0; j <= i; ++j) {
            auto [c,d] = numbers[j];
            U ad = a*d, bc = b*c, bd = b*d;
            auto norm = [&](U p, U q) {
                if (!q) return;
                U g = std::gcd(p,q);
                accept(p/g,q/g);
            };
            norm(ad+bc,bd);
            norm(ad>bc ? ad-bc : bc-ad,bd);
            norm(a*c,bd);
            norm(ad,bc);
            norm(bc,ad);
        }
        if (numbers.size() > 1000 && i > 0 && i % 8000 == 0)
            std::cerr << "input rows " << i << "/" << numbers.size() << std::endl;
    }
}

U mix(U x) {
    x ^= x >> 30; x *= UINT64_C(0xbf58476d1ce4e5b9);
    x ^= x >> 27; x *= UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    int level = std::stoi(argv[1]);
    if (level < 1 || level > 6) return 2;
    fs::path work = argv[2];
    if (!fs::create_directory(work)) throw std::runtime_error("choose an unused directory");
    std::vector<Fraction> previous{{1,1}};
    for (int n=1; n<level; ++n) {
        std::set<Fraction> next;
        combinations(previous,[&](U p,U q) { next.emplace(p,q); });
        previous.assign(next.begin(),next.end());
        std::cout << "previous level " << n << " count " << next.size() << std::endl;
    }
    constexpr size_t side = 16384, bins = 127;
    std::vector<U> bitmap(side*side/64), batch;
    constexpr size_t batchSize = 1 << 20;
    batch.reserve(batchSize);
    std::array<std::ofstream,bins> sinks;
    for (size_t i=0; i<bins; ++i) {
        sinks[i].open(work/std::to_string(i),std::ios::binary);
        if (!sinks[i]) throw std::runtime_error("open failed");
    }
    auto flush = [&] {
        std::sort(batch.begin(),batch.end());
        auto end = std::unique(batch.begin(),batch.end());
        for (auto i=batch.begin(); i!=end; ++i) {
            U packed = *i;
            size_t bin = ((packed >> 32) + 83*(packed & UINT64_C(0xffffffff))) % bins;
            sinks[bin].write(reinterpret_cast<const char*>(&packed),sizeof(U));
        }
        batch.clear();
    };
    bool zero = false;
    combinations(previous,[&](U p,U q) {
        if (!p) {zero = true;return;}
        if (p <= side && q <= side) {
            U slot = (p-1)*side+q-1;
            bitmap[slot/64] |= U{1} << (slot%64);
        } else {
            if (p > (U{1}<<32) || q > (U{1}<<32)) throw std::overflow_error("key");
            batch.push_back(((p-1)<<32)+(q-1));
            if (batch.size()==batchSize) flush();
        }
    });
    flush();
    U total = zero, sum = 0, parity = 0;
    auto record = [&](U p,U q) {
        ++total;
        U k=((q-1)<<32)+(p-1);
        sum += mix(k+UINT64_C(0x9e3779b97f4a7c15));
        parity ^= mix(k+UINT64_C(0xd6e8feb86659fd93));
    };
    for (U j=0;j<bitmap.size();++j) {
        U v=bitmap[j];
        while(v) {
            U bit=j*64+__builtin_ctzll(v);record(1+bit/side,1+bit%side);v&=v-1;
        }
    }
    for (size_t i=0;i<bins;++i) {
        sinks[i].close();
        if(!sinks[i]) throw std::runtime_error("write failed");
        auto path=work/std::to_string(i);
        U bytes=fs::file_size(path);
        if(bytes%sizeof(U)) throw std::runtime_error("truncated file");
        std::vector<U> part(bytes/sizeof(U));
        std::ifstream in(path,std::ios::binary);
        in.read(reinterpret_cast<char*>(part.data()),bytes);
        if(!in) throw std::runtime_error("read failed");
        std::sort(part.begin(),part.end());
        auto end=std::unique(part.begin(),part.end());
        for(auto it=part.begin();it!=end;++it)
            record(1+(*it>>32),1+(*it&UINT64_C(0xffffffff)));
        in.close();fs::remove(path);
    }
    fs::remove(work);
    std::cout<<"count "<<total<<"\npositive checksum sum "<<std::hex<<sum<<" xor "<<parity<<std::endl;
}
