#include <algorithm>
#include <cassert>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using U = std::uint64_t;
using Part = std::uint32_t;
namespace fs = std::filesystem;

U mix(U x) {
    x ^= x >> 30;
    x *= UINT64_C(0xbf58476d1ce4e5b9);
    x ^= x >> 27;
    x *= UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

U key(U p, U q) {
    if (!p || !q || p > (U{1} << 32) || q > (U{1} << 32))
        throw std::overflow_error("fraction does not fit positive key");
    return ((q - 1) << 32) | (p - 1);
}

struct Digest {
    U count = 0, sum = 0, parity = 0;
    void insert(U k) {
        ++count;
        sum += mix(k + UINT64_C(0x9e3779b97f4a7c15));
        parity ^= mix(k + UINT64_C(0xd6e8feb86659fd93));
    }
};

class Collector {
    static constexpr unsigned partitions = 64;
    static constexpr unsigned cache_size = 1u << 22;
    unsigned side;
    fs::path folder;
    std::vector<U> bits, cache;
    std::vector<std::ofstream> files;
    std::vector<std::vector<U>> output;
    std::unordered_set<U> expected, observed;
    bool check, found_zero = false, expect_zero = false;

    fs::path part(unsigned i) const { return folder / ("part-" + std::to_string(i)); }
    void flush(unsigned i) {
        auto& block = output[i];
        files[i].write(reinterpret_cast<const char*>(block.data()), block.size() * sizeof(U));
        if (!files[i]) throw std::runtime_error("partition write failed");
        block.clear();
    }

public:
    Collector(unsigned width, const fs::path& path, const char* reference)
        : side(width), folder(path), bits((U(side)*side + 63)/64), cache(cache_size, ~U{0}),
          files(partitions), output(partitions), check(reference != nullptr) {
        if (!fs::create_directory(folder)) throw std::runtime_error("choose a new work directory");
        for (unsigned i = 0; i < partitions; ++i) {
            files[i].open(part(i), std::ios::binary);
            if (!files[i]) throw std::runtime_error("cannot open partition");
            output[i].reserve(1u << 15);
        }
        if (check) {
            std::ifstream in(reference);
            U p,q;
            while (in >> p >> q) {
                if (p) expected.insert(key(p,q)); else expect_zero = true;
            }
            if (!in.eof()) throw std::runtime_error("bad reference file");
        }
    }

    void put(U p, U q) {
        if (p == 0) { found_zero = true; return; }
        if (check) {
            U k = key(p,q);
            if (!expected.count(k)) throw std::runtime_error("unexpected result");
            observed.insert(k);
        }
        if (p <= side && q <= side) {
            U slot = (q - 1) * side + (p - 1);
            bits[slot / 64] |= U{1} << (slot % 64);
            return;
        }
        U k = key(p,q), h = mix(k);
        auto& old = cache[h % cache_size];
        if (old == k) return;
        old = k;
        unsigned i = h >> 58;
        output[i].push_back(k);
        if (output[i].size() == (1u << 15)) flush(i);
    }

    void finish() {
        Digest all;
        for (U j = 0; j < bits.size(); ++j) {
            U v = bits[j];
            while (v) {
                U pos = 64*j + __builtin_ctzll(v);
                all.insert(key(1 + pos % side, 1 + pos / side));
                v &= v - 1;
            }
        }
        std::cout << "positive in bitmap " << all.count << std::endl;
        U bytes = 0;
        for (unsigned i = 0; i < partitions; ++i) {
            flush(i);
            files[i].close();
            if (!files[i]) throw std::runtime_error("closing partition failed");
            U size = fs::file_size(part(i));
            if (size % sizeof(U)) throw std::runtime_error("truncated partition");
            bytes += size;
            std::vector<U> v(size / sizeof(U));
            std::ifstream f(part(i), std::ios::binary);
            f.read(reinterpret_cast<char*>(v.data()), size);
            if (!f) throw std::runtime_error("partition read failed");
            std::sort(v.begin(), v.end());
            for (size_t j = 0; j < v.size(); ++j)
                if (!j || v[j] != v[j-1]) all.insert(v[j]);
            f.close();
            fs::remove(part(i));
        }
        fs::remove(folder);
        if (check && (observed != expected || found_zero != expect_zero))
            throw std::runtime_error("reference set mismatch");
        std::cout << "partition bytes " << bytes << "\npositive " << all.count
                  << "\nzero " << found_zero << "\ncount " << (all.count + found_zero)
                  << "\npositive checksum sum " << std::hex << all.sum
                  << " xor " << all.parity << std::dec << std::endl;
    }
};

struct Fraction { Part p,q; size_t pi,qi; };

int main(int argc, char** argv) {
    if (argc < 4 || argc > 5) return 2;
    unsigned width = std::stoul(argv[3]);
    if (!width || width > 65536) throw std::runtime_error("bitmap width must be 1..65536");
    std::ifstream input(argv[1]);
    if (!input) throw std::runtime_error("bad input");
    std::vector<Fraction> values;
    std::set<Part> parts;
    Part p,q;
    while (input >> p >> q) {
        if (!q || std::gcd(p,q) != 1) throw std::runtime_error("unreduced input");
        if (!p) continue;
        values.push_back({p,q,0,0}); parts.insert(p); parts.insert(q);
    }
    if (!input.eof() || values.empty()) throw std::runtime_error("bad fraction input");
    std::vector<Part> table(parts.begin(),parts.end());
    size_t size = table.size();
    std::unordered_map<Part,size_t> indices;
    for (size_t i=0; i<size; ++i) indices[table[i]]=i;
    for (auto& x:values) { x.pi=indices.at(x.p); x.qi=indices.at(x.q); }
    std::sort(values.begin(),values.end(),[](auto& x,auto& y) {
        return x.q == y.q ? x.p < y.p : x.q < y.q;
    });
    std::vector<Part> gcds(size*size), reduced(size*size);
    for (size_t i=0; i<size; ++i) for (size_t j=0; j<size; ++j) {
        auto g = std::gcd(table[i],table[j]);
        gcds[size*i+j] = g; reduced[size*i+j] = table[i]/g;
    }
    Collector collector(width,argv[2],argc == 5 ? argv[4] : nullptr);
    collector.put(0,1); // x-x for every nonempty input
    for (size_t i=0; i<values.size(); ++i) {
        const auto x = values[i];
        const auto *rp = &reduced[size*x.pi], *rq = &reduced[size*x.qi], *gq = &gcds[size*x.qi];
        for (size_t j=0; j<=i; ++j) {
            const auto y = values[j];
            const auto *yp = &reduced[size*y.pi], *yq = &reduced[size*y.qi];
            U g = gq[y.qi], d = U(rq[y.qi])*y.q;
            U left = U(x.p)*yq[x.qi], right = U(y.p)*rq[y.qi];
            for (U numerator : {left+right, left>right ? left-right : right-left}) {
                U h = g == 1 ? 1 : std::gcd(numerator,g);
                collector.put(numerator/h,d/h);
            }
            collector.put(U(rp[y.qi])*yp[x.qi],U(rq[y.pi])*yq[x.pi]);
            U a = U(rp[y.pi])*yq[x.qi], b = U(rq[y.qi])*yp[x.pi];
            collector.put(a,b); collector.put(b,a);
        }
        if (i && i%8000 == 0) std::cerr << "rows " << i << "/" << values.size() << std::endl;
    }
    // Every input set includes one. Multiplication by one reproduces any
    // positive value that could also have arisen by adding or subtracting zero.
    if (std::none_of(values.begin(),values.end(),[](auto x){return x.p == x.q;}))
        throw std::runtime_error("round must include one");
    collector.finish();
}
