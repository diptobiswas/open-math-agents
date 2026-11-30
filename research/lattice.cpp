// Search candidate multiplicative orders using two short, exact lattice relations.
#include <gmpxx.h>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using I = std::int64_t;
using Point = std::array<I,2>;
I dot(Point a, Point b) {return a[0]*b[0]+a[1]*b[1];}

void shorten(Point& a,Point& b) {
    while(true) {
        if(dot(b,b)<dot(a,a)) std::swap(a,b);
        I length=dot(a,a), product=dot(a,b);
        if(2*std::abs(product)<=length) return;
        I q=(std::abs(product)+length/2)/length;
        if(product<0) q=-q;
        b[0]-=q*a[0]; b[1]-=q*a[1];
    }
}

mpz_class relation(Point p,unsigned b) {
    I x=p[0],y=p[1];
    mpz_class positive=1,negative=1,power;
    mpz_ui_pow_ui(power.get_mpz_t(),b,std::abs(y));
    if(y>=0) positive=power; else negative=power;
    if(x>=0) positive<<=x; else negative<<=-x;
    return (y%2!=0)?mpz_class(positive+negative):mpz_class(positive-negative);
}

unsigned power2(unsigned e,unsigned n) {
    std::uint64_t x=2,a=1;
    while(e) {
        if(e&1U) a=a*x%n;
        x=x*x%n; e>>=1;
    }
    return static_cast<unsigned>(a%n);
}

int main(int argc,char**argv) {
    if(argc!=4) return 2;
    unsigned lo=std::stoul(argv[1]), hi=std::stoul(argv[2]), b=std::stoul(argv[3]);
    if(!lo||lo>hi||hi>100000000||b<3||!(b%2))return 2;
    std::vector<unsigned> phi(hi+1),T(hi+1);
    std::iota(phi.begin(),phi.end(),0);
    for(unsigned p=2;p<=hi;++p) if(phi[p]==p) {
        for(unsigned n=p;n<=hi;n+=p) phi[n]-=phi[n]/p;
    }
    unsigned hits=0;
    for(unsigned d=1;d<=hi;++d) {
        if(d>=2) {
            unsigned e=T[phi[d]];
            while(e<static_cast<unsigned>(__builtin_ctz(d)))e+=phi[d];
            T[d]=power2(e,d);
        }
        if(d<lo)continue;
        Point u{d,0},v{-static_cast<I>(T[d]),1};
        shorten(u,v);
        mpz_class a=relation(u,b), c=relation(v,b);
        mpz_class g=gcd(a,c);
        if(d<=3000) {
            mpz_class direct=gcd(mpz_class((mpz_class(1)<<d)-1),mpz_class((mpz_class(1)<<T[d])+b));
            if(direct!=g) {std::cerr<<"Mismatch "<<d<<" "<<direct<<" "<<g<<"\n";return 3;}
        }
        if(g!=1){ ++hits;std::cout<<d<<" "<<T[d]<<" "<<g<<std::endl;}
        if(d%1000000==0)std::cerr<<"reached "<<d<<'\n';
    }
    std::cerr<<"Checked orders "<<lo<<" through "<<hi<<", shift "<<b<<", nontrivial gcds "<<hits<<".\n";
}
