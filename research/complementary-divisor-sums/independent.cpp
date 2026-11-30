#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using U = std::uint64_t;
constexpr size_t block_size=1U<<18;

int main(int argc,char**argv) {
    if(argc!=2) return 1;
    U bound=std::strtoull(argv[1],nullptr,10);
    if(bound<1 || bound>1000000000000ULL) return 2;
    std::vector<unsigned> primes;
    for(unsigned p=2;U(p)*p<=2*bound+1;++p) {
        bool yes=true;
        for(auto t:primes) {
            if(U(t)*t>p) break;
            if(p%t==0) {yes=false;break;}
        }
        if(yes) primes.push_back(p);
    }
    auto prime=[&](U n) {
        if(n<2) return false;
        for(auto t:primes) {if(U(t)*t>n) break; if(n%t==0) return false;}
        return true;
    };
    // At index k the odd input is m=2k+1. Sieve 2k+3 and 4k+3 directly.
    std::vector<unsigned char> composite(block_size);
    U tested=0, eligible=0, hits=0;
    for(U first=0;first<=(bound-1)/2;first+=block_size) {
        U end=std::min<U>(first+block_size,(bound-1)/2+1);
        std::fill(composite.begin(),composite.begin()+(end-first),0);
        for(unsigned p:primes) {
            if(p==2) continue;
            if(U(p)*p>4*(end-1)+3) break;
            for(unsigned a:{2U,4U}) {
                U lo=std::max(first,(U(p)*p-3+a-1)/a);
                unsigned residue=0;
                for(unsigned j=0;j<a;++j)
                    if((U(p)*j+(a-3%a)%a)%a==0 && U(p)*j>=3) {residue=(U(p)*j-3)/a%p;break;}
                // p=3 gives residue zero, including the j=0 instance.
                U k=lo+(residue+p-lo%p)%p;
                for(;k<end;k+=p) composite[k-first]=1;
            }
        }
        for(U k=first;k<end;++k) {
            if(composite[k-first]) continue;
            U m=2*k+1, remaining=m;
            ++tested;
            std::array<U,5> factors{};
            size_t count=0;
            bool repeated=false;
            for(unsigned p:primes) {
                if(p==2) continue;
                U threshold=1;
                bool possible=true;
                for(size_t t=count;t<5;++t) {
                    if(threshold>remaining/p) {possible=false;break;}
                    threshold*=p;
                }
                if(!possible) break;
                if(count==4) break;
                if(remaining%p) continue;
                remaining/=p;
                if(remaining%p==0) {repeated=true;break;}
                factors[count++]=p;
            }
            if(repeated || count!=4 || remaining<=factors[3] || !prime(remaining)) continue;
            ++eligible;
            factors[4]=remaining;
            // Each pair of complementary divisors contains exactly one odd divisor.
            bool good=true;
            for(unsigned mask=1;mask<32 && good;++mask) {
                U d=1;
                for(unsigned j=0;j<5;++j) if(mask&(1U<<j)) d*=factors[j];
                good=prime(d+2*m/d);
            }
            if(good) {++hits;std::cout<<"m="<<m<<std::endl;}
        }
    }
    std::cout<<"bound "<<bound<<" both-prime "<<tested<<" five-distinct "<<eligible<<" hits "<<hits<<std::endl;
}
