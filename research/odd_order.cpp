#include <gmpxx.h>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

mpz_class modPower(const mpz_class& base, const mpz_class& power, const mpz_class& modulus) {
    mpz_class out;
    mpz_powm(out.get_mpz_t(),base.get_mpz_t(),power.get_mpz_t(),modulus.get_mpz_t());
    return out;
}

std::vector<unsigned> residues(unsigned limit) {
    std::vector<unsigned> phi(limit+1), tower(limit+1);
    std::iota(phi.begin(),phi.end(),0);
    for (unsigned p=2;p<=limit;++p) if (phi[p]==p) {
        for (unsigned n=p;n<=limit;n+=p) phi[n]-=phi[n]/p;
    }
    for (unsigned n=2;n<=limit;++n) {
        unsigned v=__builtin_ctz(n);
        unsigned e=tower[phi[n]];
        while(e<v) e+=phi[n];
        tower[n]=modPower(2,e,n).get_ui();
    }
    return tower;
}

int main(int argc,char**argv) {
    if (argc!=4) return 2;
    const unsigned limit=std::stoul(argv[1]), b=std::stoul(argv[2]), cap=std::stoul(argv[3]);
    if (!limit || b<3 || b%2==0) return 2;
    auto T=residues(limit);
    unsigned hits=0;
    for (unsigned r=1;r<=limit;r+=2) {
        mpz_class M;
        mpz_ui_pow_ui(M.get_mpz_t(),b,r);
        M+=1;
        M>>=mpz_scan1(M.get_mpz_t(),0);
        if (M==1) continue;
        mpz_class v;
        if (r>1) {
            mpz_class e=T[r],mod=r;
            if (!mpz_invert(v.get_mpz_t(),e.get_mpz_t(),mod.get_mpz_t())) return 3;
        }
        mpz_class odd=modPower(-mpz_class(b),v,M), inverse;
        if (!mpz_invert(inverse.get_mpz_t(),odd.get_mpz_t(),M.get_mpz_t())) return 4;
        mpz_class u=(2*inverse)%M;
        unsigned bound=mpz_sizeinbase(M.get_mpz_t(),2);
        if (cap) bound=std::min(bound,cap);
        for (unsigned k=0;k<bound;++k) {
            u=(u*u)%M;
        }
        mpz_class g=gcd(M,mpz_class(u-1));
        if (g>1) {++hits;std::cout<<"r "<<r<<" gcd "<<g<<std::endl;}
    }
    std::cout<<"Completed odd r through "<<limit<<", shift "<<b<<", squaring cap "<<cap
             <<" (0 means exhaustive), hits "<<hits<<".\n";
}
