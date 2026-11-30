#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
constexpr unsigned cap = 50000, block = 1<<19, first = 2*cap+1;

std::vector<unsigned> primes(U max) {
    std::vector<bool> composite(max+1);
    std::vector<unsigned> out;
    for (unsigned p=2;p<=max;++p) if (!composite[p]) {
        out.push_back(p);
        for(U j=U(p)*p;j<=max;j+=p) composite[j]=true;
    }
    return out;
}

// Mark two linear forms by Eratosthenes, starting each prime at its square.
std::vector<unsigned char> centers(const std::vector<unsigned>& ps,U low,U high) {
    std::vector<unsigned char> bits(high-low+1,1);
    if (!low) bits[0]=0;
    for (U p:ps) {
        if (p<5) continue;
        if (p*p>6*high+1) break;
        U inv = (p%6==5 ? p+1 : 5*p+1)/6;
        for (int sign : {-1,1}) {
            U residue = sign==-1 ? inv : p-inv;
            U start = std::max(low,(p*p-sign+5)/6);
            start += (residue+p-start%p)%p;
            for(U j=start;j<=high;j+=p) bits[j-low]=0;
        }
    }
    return bits;
}

int main(int argc,char** argv) {
    if(argc!=2) return 2;
    U limit=std::stoull(argv[1]);
    if(limit<first || limit>10000000000ULL) return 2;
    auto ps=primes(250000); // above sqrt(6 * 10^10 + 1)
    auto c=centers(ps,0,first+2);
    // Independent check of the segmented sieve at the initial segment.
    auto smallPrimes=primes(6*(first+2)+1);
    for(unsigned i=1;i<c.size();++i) {
        bool expected=std::binary_search(smallPrimes.begin(),smallPrimes.end(),6*i-1)
                   && std::binary_search(smallPrimes.begin(),smallPrimes.end(),6*i+1);
        if(c[i]!=expected) throw std::logic_error("center sieve");
    }
    std::vector<unsigned> small, all;
    for(unsigned i=1;i<c.size();++i) if(c[i]) {
        all.push_back(i);
        if(i<=cap) small.push_back(i);
    }
    std::vector<unsigned> pairs(c.size()), counts(3*first+6);
    for(size_t i=0;i<all.size();++i)
        for(size_t j=i;j<all.size()&&all[i]+all[j]<c.size();++j) ++pairs[all[i]+all[j]];
    unsigned lastLow=0;
    for(unsigned m=1;m<=first+1;++m) {
        unsigned strict=pairs[m]-(m%2==0 && c[m/2]);
        if(strict<2) lastLow=m;
        counts[3*m-1]=pairs[m]+c[m-1];
        counts[3*m]=2*pairs[m]-(m%2==0 && c[m/2])+(m==1);
        counts[3*m+1]=pairs[m]+c[m];
    }
    if(lastLow!=4089) throw std::runtime_error("unexpected sparse center sum");
    std::cout<<"last center sum below "<<first+2<<" with fewer than two strict pairs: "<<lastLow<<"\n";
    for(unsigned n=2;n<=3*first;++n) if(counts[n-1]==counts[n] && counts[n]==counts[n+1])
        std::cout<<"plateau "<<n<<" "<<counts[n]<<"\n";
    unsigned largest=0;
    U nb=0, fallback=0;
    auto isPrime=[&](U n) {
        if(n<2) return false;
        for(U p:ps) {
            if(p*p>n) return true;
            if(n%p==0) return false;
        }
        return true;
    };
    auto isCenter=[&](U u) { return u && isPrime(6*u-1) && isPrime(6*u+1); };
    for(U low=first;low<=limit;low+=block) {
        U high=std::min(limit,low+block-1), offset=low-cap;
        auto candidates=centers(ps,offset,high);
        std::vector<U> packed((candidates.size()+63)/64+1);
        for(size_t k=0;k<candidates.size();++k) if(candidates[k]) packed[k/64]|=U(1)<<(k%64);
        size_t size=(high-low+64)/64;
        std::vector<U> once(size),twice(size);
        unsigned tail=(high-low+1)%64;
        if(tail) twice.back()=~((U(1)<<tail)-1);
        std::vector<unsigned> open(size);
        std::iota(open.begin(),open.end(),0);
        for(unsigned u:small) {
            unsigned start=cap-u, shift=start%64;
            size_t left=0;
            for(auto i:open) {
                size_t pos=i+start/64;
                U hits=packed[pos]>>shift;
                if(shift) hits|=packed[pos+1]<<(64-shift);
                twice[i]|=once[i]&hits;
                once[i]|=hits;
                if(twice[i]!=~U(0)) open[left++]=i;
            }
            open.resize(left);
            if(open.empty()) {largest=std::max(largest,u);break;}
        }
        if(!open.empty()) {
            for(unsigned i:open) for(unsigned j=0;j<64;++j)
                if(!(twice[i]&(U(1)<<j))) {
                    U m=low+64*i+j;
                    unsigned hits=0;
                    for(U u=1;2*u<m && hits<2;++u)
                        if(isCenter(u) && isCenter(m-u)) {
                            ++hits;
                            std::cerr<<"fallback witness "<<m<<" "<<u<<" "<<m-u<<"\n";
                        }
                    if(hits<2) throw std::runtime_error("center sum with fewer than two strict pairs");
                    ++fallback;
                }
        }
        ++nb;
    }
    std::cout<<"two distinct unequal-center pairs for every m in ["<<first<<", "<<limit<<"]\n"
             <<"largest small center used "<<largest<<" blocks "<<nb<<" fallback "<<fallback<<"\n"
             <<"A175931 checked through n="<<3*limit+1<<"\n";
}
