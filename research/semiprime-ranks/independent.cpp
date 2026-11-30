// Independent rank verifier using only segmented Eratosthenes and the prime-pair sum.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using U=std::uint64_t;
constexpr U small=10000000, slots=1<<18;
int main(int argc,char** argv){
    std::ifstream in(argc>1?argv[1]:"rank-certificate.txt");std::vector<std::pair<U,U>> ranks;U x,w;
    while(in>>x>>w)ranks.push_back({x,w});
    if(ranks.empty())return 2;
    std::vector<unsigned> ps,pi(small+1);
    std::vector<bool> com(small+1);com[0]=com[1]=1;
    for(U i=2;i<=small;++i){
        pi[i]=pi[i-1]+!com[i];if(com[i])continue;ps.push_back(i);
        if(i*i<=small)for(U j=i*i;j<=small;j+=i)com[j]=1;
    }
    std::vector<U> queries;
    for(auto [k,v]:ranks)for(U p:ps){
        if(p*p>k||k/p<=small)break;
        queries.push_back(k/p);
    }
    std::sort(queries.begin(),queries.end());queries.erase(std::unique(queries.begin(),queries.end()),queries.end());
    std::unordered_map<U,unsigned> counts;
    U index=0,prior=pi[small],last=queries.back();
    std::vector<U> bits(slots/64),prefix(slots/64+1),next(ps.size());
    U first=small+1;
    for(U j=1;j<ps.size();++j){
        U p=ps[j];if(p*p>last)break;
        U n=std::max(p*p,(first+p-1)/p*p);next[j]=n%2?n:n+p;
    }
    for(U lo=first;lo<=last;lo+=2*slots){
        U end=lo+2*slots;
        std::fill(bits.begin(),bits.end(),~U(0));
        for(U j=1;j<ps.size();++j){
            U p=ps[j];if(p*p>=end || p*p>last)break;
            U n=next[j];for(;n<end;n+=2*p){U s=(n-lo)/2;bits[s/64]&=~(U(1)<<(s%64));}
            next[j]=n;
        }
        prefix[0]=prior;
        for(U j=0;j<bits.size();++j)prefix[j+1]=prefix[j]+__builtin_popcountll(bits[j]);
        while(index<queries.size()&&queries[index]<end){
            U z=queries[index++],i=(z-lo)/2;
            counts[z]=prefix[i/64]+__builtin_popcountll(bits[i/64]&(~U(0)>>(63-i%64)));
        }
        prior=prefix.back();
    }
    for(auto [k,expected]:ranks){
        U out=0;
        for(U j=0;j<ps.size()&&U(ps[j])*ps[j]<=k;++j){
            U q=k/ps[j];out+=(q<=small?pi[q]:counts.at(q))-j;
        }
        if(out!=expected)throw std::logic_error("rank mismatch");
    }
    std::cout<<"Verified "<<ranks.size()<<" semiprime ranks and "<<queries.size()
             <<" distinct large prime-count arguments through "<<last<<" by segmented Eratosthenes.\n";
}
