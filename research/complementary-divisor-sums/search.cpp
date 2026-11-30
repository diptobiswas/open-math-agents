#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <vector>

using u64 = std::uint64_t;
using u128 = __uint128_t;
constexpr std::array<int, 20> moduli{3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73};

u64 power(u64 x, u64 e, u64 n) {
    u64 y = 1;
    for (; e; e >>= 1, x = u128(x) * x % n)
        if (e & 1) y = u128(y) * x % n;
    return y;
}

// The first seven prime bases suffice below 341550071728321.
bool prime(u64 n) {
    for (int p : {2,3,5,7,11,13,17}) if (n % p == 0) return n == p;
    if (n < 2) return false;
    unsigned s = __builtin_ctzll(n-1);
    for (int p : {2,3,5,7,11,13,17}) {
        u64 x = power(p,(n-1)>>s,n);
        if (x == 1 || x == n-1) continue;
        for (unsigned j=1; j<s && x!=n-1; ++j) x = u128(x)*x % n;
        if (x != n-1) return false;
    }
    return true;
}

struct Search {
    u64 limit, bases=0, candidates=0, survivors=0, hits=0;
    std::vector<int> primes;
    std::ofstream certificate;
    std::vector<bool> composite;
    int inverse[74][74]{};
    explicit Search(u64 bound) : limit(bound) {
        int maxq = int(bound/1155);
        composite.resize(maxq+1);
        for (int p=2;p<=maxq;++p) if (!composite[p]) {
            if (p!=2) primes.push_back(p);
            if (p <= maxq/p)
                for (u64 j=u64(p)*p;j<=u64(maxq);j+=p) composite[j]=true;
        }
        for (int p:moduli) for (int x=1;x<p;++x)
            inverse[p][x]=int(power(x,p-2,p));
    }
    void last(int i,u64 b,const std::array<int,4>& f) {
        ++bases;
        int stop=std::upper_bound(primes.begin()+i,primes.end(),limit/b)-primes.begin();
        if (stop<=i) return;
        std::array<u64,32> div{1};
        int count=1;
        for (int p : {2,f[0],f[1],f[2],f[3]}) {
            for (int j=0;j<count;++j) div[count+j]=div[j]*p;
            count*=2;
        }
        bool forbidden[20][74]{};
        for (size_t k=0;k<moduli.size();++k) {
            int p=moduli[k], nb=2*b%p;
            if (!nb) continue;
            // If d*q+(2b)/d vanishes, q = -(2b)/d^2 modulo p.
            for (auto d:div) {
                int x=d%p, r=nb*inverse[p][x*x%p]%p;
                forbidden[k][p-r]=true;
            }
        }
        candidates+=stop-i;
        for (;i<stop;++i) {
            u64 q=primes[i];
            bool ok=true;
            for (size_t k=0;k<moduli.size();++k)
                if (forbidden[k][q%moduli[k]]) {ok=false;break;}
            if (!ok) continue;
            ++survivors;
            if (certificate.is_open()) {
                int least=100000;
                u64 divisor=0, value=0;
                for (auto d:div) {
                    u64 v=d*q+2*b/d;
                    for (int p:primes) {
                        if (p>=least || u64(p)*p>v) break;
                        if (v%p==0) {least=p;divisor=d*q;value=v;break;}
                    }
                }
                if (!divisor) {std::cerr<<"No small witness for "<<b*q<<std::endl;}
                else certificate<<b*q<<" "<<divisor<<" "<<least<<" "<<value/least<<"\n";
            }
            for (auto d:div) if (!prime(d*q+2*b/d)) {ok=false;break;}
            if (ok) {
                ++hits;
                std::cout << "m=" << b*q << " factors";
                for (int v:f) std::cout << " " << v;
                std::cout << " " << q << std::endl;
            }
        }
    }
    void visit(int depth,int start,u64 b,std::array<int,4>& f) {
        if (depth==4) {last(start,b,f);return;}
        for (int i=start;i+4-depth<(int)primes.size();++i) {
            u64 t=b;
            bool fits=true;
            for (int j=i;j<=i+4-depth;++j) {
                if (t>limit/primes[j]) {fits=false;break;}
                t*=primes[j];
            }
            if (!fits) break;
            f[depth]=primes[i];
            visit(depth+1,i+1,b*primes[i],f);
        }
    }
};
int main(int argc,char**argv) {
    if(argc<2 || argc>3) return 1;
    u64 bound=std::strtoull(argv[1],nullptr,10);
    if(bound<15015 || bound>1100000000000ULL) return 2;
    Search s(bound);
    if(argc==3) {s.certificate.open(argv[2]);if(!s.certificate) return 3;}
    std::array<int,4> f{};
    s.visit(0,0,1,f);
    std::cout<<"bound "<<bound<<" bases "<<s.bases<<" candidates "<<s.candidates
             <<" survivors "<<s.survivors<<" hits "<<s.hits<<std::endl;
}
