// Exact rank bounds and segmented factorization in the surviving intervals.
#ifndef REPLAY
#include <primecount.h>
#endif
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
#ifdef REPLAY
constexpr U limit=1000000;
#else
constexpr U limit=200000000;
#endif
constexpr U segment=1000000;
std::vector<U> words((limit+64)/64,~U(0));
std::vector<unsigned> sums(words.size()+1), primes;
std::map<U,U> cache;
bool prime(U n){return (words[n/64]>>(n%64))&1;}
void clear(U n){words[n/64]&=~(U(1)<<(n%64));}
void init(){
    clear(0);clear(1);
    for(U p=2;p*p<=limit;++p)if(prime(p))
        for(U j=p*p;j<=limit;j+=p)clear(j);
    for(U i=0;i<words.size();++i)sums[i+1]=sums[i]+__builtin_popcountll(words[i]);
    for(unsigned p=2;p<=1000000;++p)if(prime(p))primes.push_back(p);
#ifdef REPLAY
    std::ifstream cert("rank-certificate.txt");U x,v;
    while(cert>>x>>v)cache.emplace(x,v);
    if(cache.empty())throw std::logic_error("missing rank certificate");
#else
    primecount_set_num_threads(1);
#endif
}
#ifndef REPLAY
U pi(U x){
    if(x>limit)return primecount_pi(x);
    U h=x%64;
    return sums[x/64]+__builtin_popcountll(words[x/64]&(~U(0)>>(63-h)));
}
#endif
U rankat(U x){
    auto it=cache.find(x);if(it!=cache.end())return it->second;
#ifdef REPLAY
    throw std::logic_error("missing certified endpoint");
#else
    U total=0;
    for(U i=0;i<primes.size();++i){
        U p=primes[i];
        if(p*p>x)break;
        total+=pi(x/p)-i;
    }
    cache[x]=total;return total;
#endif
}
std::vector<std::pair<U,U>> intervals;
unsigned pruned=0;
void subdivide(U left,U right){
    // Contains only integer indices in the half-open interval [left,right).
    if(7*rankat(right-1)<left || right-1<7*rankat(left)){++pruned;return;}
    if(right-left<=segment){
        if(!intervals.empty()&&intervals.back().second==left)intervals.back().second=right;
        else intervals.push_back({left,right});
        return;
    }
    U mid=left+(right-left)/2;
    subdivide(left,mid);subdivide(mid,right);
}
void scan(U L,U R){
    U rank=rankat(L-1);
    for(U left=L;left<R;left+=segment){
        U end=std::min(R,left+segment),len=end-left;
        std::vector<U> rem(len);std::vector<unsigned char> omega(len);
        for(U i=0;i<len;++i)rem[i]=left+i;
        for(U p:primes){
            if(p*p>=end)break;
            for(U m=(left+p-1)/p*p;m<end;m+=p){
                U i=m-left;
                do{rem[i]/=p;++omega[i];}while(rem[i]%p==0);
            }
        }
        for(U i=0;i<len;++i)if(omega[i]+(rem[i]>1)==2){
            U m=left+i;++rank;
            if(m%rank==0)std::cout<<"hit "<<m<<" rank "<<rank<<" quotient "<<m/rank<<std::endl;
        }
    }
    if(rank!=rankat(R-1))throw std::logic_error("segmented rank discrepancy");
}
int main(){
    init();
    scan(1,10000001);
    std::ifstream in("ranges.txt");U l,r;unsigned roots=0;
    while(in>>l>>r){++roots;subdivide(l,r+1);}
    if(!roots)throw std::logic_error("no middle interval read");
    std::cout<<"rank queries "<<cache.size()<<" pruned intervals "<<pruned<<std::endl;
    for(auto [a,b]:intervals){
        std::cout<<"direct factorization ["<<a<<","<<b<<")"<<std::endl;
        scan(a,b);
    }
#ifndef REPLAY
    std::ofstream certificate("rank-certificate.txt");
    for(auto [x,rank]:cache)certificate<<x<<" "<<rank<<"\n";
#endif
}
