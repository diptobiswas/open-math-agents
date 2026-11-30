#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using U=std::uint64_t;
using W=__uint128_t;
constexpr unsigned mod=64*9*7;
W cube(U x) { return W(x)*x*x; }
unsigned residue(unsigned x) { return (U(x)*x%mod*x)%mod; }

int main(int argc,char**argv) {
    if(argc!=2) return 2;
    U limit=std::stoull(argv[1]);
    if(!limit||limit>100000000000ULL) throw std::runtime_error("supported range 1 to 10^11");
    std::vector<bool> square(mod),sq(5*11*13);
    for(unsigned i=0;i<mod;++i) square[U(i)*i%mod]=true;
    for(unsigned i=0;i<sq.size();++i) sq[U(i)*i%sq.size()]=true;
    std::vector<std::vector<unsigned short>> wheel(mod);
    for(unsigned a=0;a<mod;++a) for(unsigned k=0;k<mod;++k)
        if(square[(residue(a)+residue(k)+mod-U(k)*k%mod)%mod]) wheel[a].push_back(k);
    U k=1;
    for(U a=1;k<=limit;++a) {
        W a3=cube(a);
        U end=U(std::sqrt(double(a3)));
        while(W(end+1)*(end+1)<=a3) ++end;
        while(W(end)*end>a3) --end;
        end=std::min(limit,end);
        const auto& ok=wheel[a%mod];
        for(U base=k/mod*mod;base<=end;base+=mod) {
            auto it=std::lower_bound(ok.begin(),ok.end(),k>base?k-base:0);
            for(;it!=ok.end()&&base+*it<=end;++it) {
                U t=base+*it;
                W t2=W(t)*t, t3=t2*t, value=t3+(a3-t2);
                if(!sq[U(value%sq.size())])continue;
                U b=U(std::sqrt(double(value)));
                while(W(b+1)*(b+1)<=value)++b;
                while(W(b)*b>value)--b;
                if(W(b)*b==value && W(b-1)*(b-1)<t3)
                    std::cout<<t<<" "<<a<<" "<<b<<" "<<U(a3-t2)<<std::endl;
            }
        }
        k=end+1;
    }
    std::cerr<<"Exhausted 1 through "<<limit<<"\n";
}
