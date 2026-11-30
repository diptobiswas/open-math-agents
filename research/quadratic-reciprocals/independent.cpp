// Independent prefix verification by deterministic strong primality tests.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using U=std::uint64_t;using B=unsigned __int128;
constexpr U N=1500000000;
constexpr B scale=B(1000000000000000ULL)*1000000000000000ULL;
struct Montgomery {
    U n,minusInverse,one;
    explicit Montgomery(U v) : n(v) {
        U i=1;for(int j=0;j<6;++j)i*=2-n*i;
        minusInverse=-i;one=(B(1)<<64)%n;
    }
    U mul(U a,U b) const {
        B z=B(a)*b;U m=U(z)*minusInverse;
        U x=(z+B(m)*n)>>64;return x>=n?x-n:x;
    }
    U power(U a,U e) const {
        U x=one;a=(B(a)<<64)%n;
        for(;e;e>>=1,a=mul(a,a))if(e&1)x=mul(x,a);
        return x;
    }
};
bool isPrime(U n){
    constexpr U bases[]={2,3,5,7,11,13,17,19,23,29,31,37};
    if(n<2)return false;
    for(U a:bases)if(n%a==0)return n==a;
    int s=__builtin_ctzll(n-1);U d=(n-1)>>s;
    Montgomery mod(n);
    for(U a:bases){
        U x=mod.power(a,d);
        if(x==mod.one || x==n-mod.one)continue;
        bool pass=false;
        for(int k=1;k<s;++k){x=mod.mul(x,x);if(x==n-mod.one){pass=true;break;}}
        if(!pass)return false;
    }
    return true;
}
std::string digits(B v){
    std::string s;
    do{s.push_back('0'+int(v%10));v/=10;}while(v);
    std::reverse(s.begin(),s.end());return s;
}
int main(){
    std::vector<bool> keep(N/10,true);
    for(U p=7;p<8000;p+=2){
        bool prime=true;
        for(U d=3;d*d<=p;d+=2)if(p%d==0){prime=false;break;}
        if(!prime || p%4!=1)continue;
        for(U i=0;i<p;++i){
            U a=10*i+4,b=a+2;
            if((a*a+1)%p && (b*b+1)%p)continue;
            for(U j=i;j<N/10;j+=p){
                U m=10*j+4;
                if(m*m+1>p && (m+2)*(m+2)+1>p)keep[j]=false;
            }
        }
    }
    U count=1;B sum=scale/5+scale/17;
    for(U j=0;j<N/10;++j)if(keep[j]){
        U m=10*j+4,a=m*m+1,b=(m+2)*(m+2)+1;
        if(isPrime(a)&&isPrime(b)){++count;sum+=scale/a+scale/b;}
    }
    std::cout<<N<<" "<<count<<" "<<digits(sum)<<" "<<digits(sum+2*count)<<"\n";
}
