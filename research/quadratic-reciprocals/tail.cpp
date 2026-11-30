// Bound a finite tail by crossing out pairs with a small prime divisor.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using U=std::uint64_t;using B=unsigned __int128;
constexpr B scale=B(1000000000000000ULL)*1000000000000000ULL;
struct Strike { U p,next; };
int main(int argc,char** argv) {
    U N=argc>1?std::stoull(argv[1]):1500000000ULL;
    U T=argc>2?std::stoull(argv[2]):60000000000ULL;
    if(N<100000 || N%10 || T%10 || N>=T || T>1000000000000ULL)return 2;
    std::vector<Strike> strikes;
    // Sieve both polynomials modulo each prime <= 20000.
    std::vector<bool> composite(20001);
    for(U p=2;p<=20000;++p) {
        if(composite[p])continue;
        for(U j=p*p;j<=20000;j+=p)composite[j]=true;
        if(p%4!=1 || p==5)continue;
        U r=1;while(r*r%p!=p-1)++r;
        U k=1;while((k*p+1)%10)++k;
        U inv=(k*p+1)/10;
        for(U shift:{4u,6u})for(U t:{r,p-r}){
            U b=((t+p-shift)%p)*inv%p;
            U first=N/10+(b+p-(N/10)%p)%p;
            strikes.push_back({p,first});
        }
    }
    constexpr U block=1<<17;
    std::vector<unsigned char> keep(block);
    B upper=0;U count=0;
    for(U a=N/10;a<T/10;a+=block){
        U b=std::min(a+block,T/10);
        std::fill(keep.begin(),keep.begin()+(b-a),1);
        for(auto &s:strikes){
            U j=s.next;
            for(;j<b;j+=s.p)keep[j-a]=0;
            s.next=j;
        }
        U c=0;for(U i=0;i<b-a;++i)c+=keep[i];
        U m=10*a+4;B denom=B(m)*m+1;
        upper+=c*((2*scale+denom-1)/denom);count+=c;
    }
    std::string digits;
    do{digits.push_back('0'+int(upper%10));upper/=10;}while(upper);
    std::reverse(digits.begin(),digits.end());
    std::cout<<N<<" "<<T<<" "<<count<<" "<<digits<<"\n";
}
