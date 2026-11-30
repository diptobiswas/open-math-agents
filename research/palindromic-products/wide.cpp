#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
using U=std::uint64_t;
using W=__uint128_t;
constexpr U B=10000000000000000ULL;
struct Number {
    U high,middle,low;
    bool operator<(const Number& o) const {
        if(high!=o.high) return high<o.high;
        if(middle!=o.middle) return middle<o.middle;
        return low<o.low;
    }
};
std::array<U,17> ten;
Number cube(U t,unsigned delta){
    W square=W(t-1)*(t+1);
    W low=(square%B)*t+delta,upper=(square/B)*t+low/B;
    return {U(upper/B),U(upper%B),U(low%B)};
}
Number scaled(U p,int e){
    W tmp=W(p)*ten[e%16];
    switch(e/16){
    case 0:return {0,U(tmp/B),U(tmp%B)};
    case 1:return {U(tmp/B),U(tmp%B),0};
    case 2:return {U(tmp),0,0};
    default:throw std::logic_error("scale");
    }
}
U lower(U p,int e,unsigned delta,const Number& bound){
    U t=std::max<U>(1,std::cbrt((long double)p*std::pow((long double)10,e)));
    while(cube(t,delta)<bound) ++t;
    while(t>1 && !(cube(t-1,delta)<bound)) --t;
    return t;
}
U reverse(U v,int k){
    U answer=0;
    while(k--){answer=10*answer+v%10;v/=10;}
    return answer;
}
U top(const Number& n,int shift) {
    if(shift>=32) return n.high/ten[shift-32];
    if(shift>=16) return (W(n.high)*B+n.middle)/ten[shift-16];
    if(n.high) throw std::logic_error("large prefix");
    return (W(n.middle)*B+n.low)/ten[shift];
}
std::string decimal(const Number& n){
    std::ostringstream s;
    if(n.high) s<<n.high<<std::setw(16)<<std::setfill('0')<<n.middle<<std::setw(16)<<n.low;
    else if(n.middle) s<<n.middle<<std::setw(16)<<std::setfill('0')<<n.low;
    else s<<n.low;
    return s.str();
}
int main(int argc,char** argv){
    if(argc!=3) return 2;
    int first=std::atoi(argv[1]),last=std::atoi(argv[2]);
    if(first<1 || first>last || last>48) return 2;
    ten[0]=1;for(int i=1;i<=16;++i) ten[i]=10*ten[i-1];
    for(int len=first;len<=last;++len){
        int k=(len+5)/6,extra=std::min(k+3,len);
        U mod=ten[k],count=0,hits=0;
        for(unsigned delta:{0,1}) for(U r=0;r<mod;++r){
            W x=r;U suffix=(x*x*x+mod-r+delta)%mod;
            if(suffix%10==0) continue;
            U lead=reverse(suffix,k);
            auto left=scaled(lead,len-k),right=scaled(lead+1,len-k);
            U lo=std::max<U>(2,lower(lead,len-k,delta,left));
            U hi=lower(lead+1,len-k,delta,right);
            for(U t=lo+(r+mod-lo%mod)%mod;t<hi;t+=mod){
                ++count;
                auto v=cube(t,delta);
                if(reverse(v.low%ten[extra],extra)!=top(v,len-extra)) continue;
                auto d=decimal(v);
                if(std::equal(d.begin(),d.end(),d.rbegin())){
                    ++hits;std::cout<<"match n="<<t-1<<" offset="<<delta<<" digits="<<len<<std::endl;
                }
            }
        }
        std::cout<<"digits "<<len<<" candidates "<<count<<" matches "<<hits<<std::endl;
    }
}
