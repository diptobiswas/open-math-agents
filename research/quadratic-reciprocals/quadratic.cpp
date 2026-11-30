// Exact sieve for pairs m^2+1 and (m+2)^2+1. Input is a multiple of ten.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using U = std::uint64_t;
using B = unsigned __int128;
constexpr B scale = B(1000000000000000ULL)*1000000000000000ULL;
std::string decimal(B x) {
    std::string s;
    do { s.push_back('0'+int(x%10));x/=10; } while(x);
    std::reverse(s.begin(),s.end());return s;
}
U power(U b,U e,U p) {
    U a=1;
    for (;e;e>>=1,b=b*b%p) if(e&1) a=a*b%p;
    return a;
}
U root(U p) {
    // For a quadratic nonresidue b, b^((p-1)/4) squares to -1.
    for (U b=2;;++b) {
        U r=power(b,(p-1)/4,p);
        if(r*r%p==p-1)return r;
    }
}
int main(int argc,char** argv) {
    U N=argc==2?std::stoull(argv[1]):300000000;
    if(N<100 || N>4000000000ULL || N%10)throw std::invalid_argument("use a multiple of ten up to four billion");
    U limit=N+2,K=N/10;
    std::vector<bool> composite(limit/2+1),allow(K,true);
    for(U p=3;p*p<=limit;p+=2) if(!composite[p/2])
        for(U n=p*p;n<=limit;n+=2*p)composite[n/2]=true;
    for(U p=13;p<=limit;p+=4) {
        if(composite[p/2])continue;
        U r=root(p);
        U k=1;while((k*p+1)%10)++k;
        U inv=(k*p+1)/10;
        for(U shift : {4u,6u})for(U t : {r,p-r}) {
            U start=((t+p-shift)%p)*inv%p;
            // Each factor below its own sieve prime still has to be protected when equal.
            for(U j=start;j<K;j+=p) {
                U b=10*j+shift;
                if(b*b+1!=p)allow[j]=false;
            }
        }
    }
    B lo=scale/5+scale/17; U count=1;
    for(U i=0;i<K;++i) {
        if(allow[i]){
            U m=10*i+4,b=m+2;
            lo+=scale/(m*m+1)+scale/(b*b+1);++count;
        }
        U cutoff=10*(i+1);
        if(cutoff==1000000 || cutoff==40000000 || cutoff==300000000 || cutoff==500000000 || cutoff==1000000000 || cutoff==N)
          std::cout<<cutoff<<" "<<count<<" "<<decimal(lo)<<" "<<decimal(lo+2*count)<<"\n";
    }
}
