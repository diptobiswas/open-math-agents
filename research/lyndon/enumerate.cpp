#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <stdexcept>
#include <algorithm>

using U = __uint128_t;
std::array<int,40> bits{};
int length;
std::uint64_t terms=0;
U total=0;
std::string decimal(U x) {
    std::string s;
    do { s.push_back(char('0'+x%10)); x/=10; } while(x);
    std::reverse(s.begin(),s.end());
    return s;
}
bool only12(U x) {
    while(x) {
        unsigned d=x%10;
        if(d!=1 && d!=2) return false;
        x/=10;
    }
    return true;
}
void words(int t,int period,U prefix) {
    if(t>length) {
        if(period!=length) return;
        if(total>~U(0)-prefix) throw std::overflow_error("partial sum");
        total+=prefix;++terms;
        if(only12(total)) std::cout<<"match "<<terms<<" "<<decimal(prefix)<<" "<<decimal(total)<<"\n";
        return;
    }
    int copied=bits[t-period];
    bits[t]=copied;
    words(t+1,period,10*prefix+1+copied);
    if(copied==0) {
        bits[t]=1;
        words(t+1,t,10*prefix+2);
    }
}
int main(int argc,char**argv) {
    if(argc!=2) return 2;
    int stop=std::stoi(argv[1]);
    if(stop<1||stop>30) return 2;
    for(length=1;length<=stop;++length) {
        bits.fill(0);
        words(1,1,0);
        std::cout<<"length "<<length<<" cumulative-count "<<terms<<" cumulative-sum "<<decimal(total)<<std::endl;
    }
}
