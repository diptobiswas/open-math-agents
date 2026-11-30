#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
using U=std::uint64_t;
using W=__uint128_t;

W value(U t,unsigned k) {return W(t)*(t-1)*(t+1)+k;}
U lower(W bound,unsigned k){
    U t=std::max<U>(1,std::cbrt((long double)bound));
    while(value(t,k)<bound) ++t;
    while(t>1 && value(t-1,k)>=bound) --t;
    return t;
}
U reverse(U value,unsigned length){
    U out=0;
    while(length--){out=out*10+value%10;value/=10;}
    return out;
}
bool palindrome(W value){
    W rem=value,rev=0;
    while(rem){rev=10*rev+rem%10;rem/=10;}
    return value==rev;
}
int main(int argc,char** argv){
    if(argc!=2) return 2;
    unsigned last=std::atoi(argv[1]);
    if(last<1 || last>36) return 2;
    std::array<W,37> ten;ten[0]=1;
    for(unsigned j=1;j<=36;++j) ten[j]=ten[j-1]*10;
    for(unsigned len=1;len<=last;++len){
        unsigned k=(len+5)/6;
        U mod=ten[k],count=0,hits=0;
        W scale=ten[len-k];
        for(unsigned delta:{0,1}) for(U r=0;r<mod;++r){
            W x=r; U suffix=(x*x*x+mod-r+delta)%mod;
            if(suffix%10==0) continue;
            U lead=reverse(suffix,k);
            U lo=std::max<U>(2,lower(lead*scale,delta));
            U hi=lower((lead+1)*scale,delta);
            U t=lo+(r+mod-lo%mod)%mod;
            for(;t<hi;t+=mod){
                ++count;
                if(palindrome(value(t,delta))){
                    ++hits;
                    std::cout<<"match n="<<t-1<<" offset="<<delta<<" digits="<<len<<std::endl;
                }
            }
        }
        std::cout<<"digits "<<len<<" candidates "<<count<<" matches "<<hits<<std::endl;
    }
}
