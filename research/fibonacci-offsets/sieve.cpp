#include <algorithm>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using U = std::uint64_t;

// The modulus in this experiment never exceeds 2 * limit + 2.
U fibonacci(U index, U modulus) {
    if (index == 0) return 0;
    U a = 0, b = 1;
    for (int bit = 63 - __builtin_clzll(index); bit >= 0; --bit) {
        const U even = a * ((2*b + modulus - a) % modulus) % modulus;
        const U odd = (a*a + b*b) % modulus;
        if ((index >> bit) & 1) {
            a = odd;
            b = (even + odd) % modulus;
        } else {
            a = even;
            b = odd;
        }
    }
    return a;
}

int main(int argc, char** argv) {
    if (argc != 3) return 1;
    const U limit = std::stoull(argv[1]);
    if (limit < 20 || limit > 20000000) return 1;
    const U stop = 2*limit+2;
    std::vector<unsigned> spf(stop+2), ranks(stop+1), witness(limit+1);
    for (U p=2; p<=stop+1; ++p) {
        if (spf[p]) continue;
        for (U j=p; j<=stop+1; j+=p) if (!spf[j]) spf[j]=p;
    }
    U remaining=limit;
    for (U d=2; d<=stop && remaining; ++d) {
        U p=spf[d], rank=0;
        if (d==p) {
            if (p==2) rank=3;
            else if (p==5) rank=5;
            else rank=(p%5==1 || p%5==4) ? p-1 : p+1;
            U original=rank;
            for (U k=original; k>1; ) {
                U f=spf[k];
                while (k%f==0) k/=f;
                while (rank%f==0 && fibonacci(rank/f,p)==0) rank/=f;
            }
        } else {
            U coprime_part=d;
            while (coprime_part%p==0) coprime_part/=p;
            if (coprime_part>1)
                rank=std::lcm(U(ranks[coprime_part]),U(ranks[d/coprime_part]));
            else {
                rank=ranks[d/p];
                if (fibonacci(rank,d)!=0) rank*=p;
            }
        }
        if (!rank || fibonacci(rank,d)) return 2;
        ranks[d]=rank;
        for (U m=rank; m<d; m+=rank) {
            U n=d-m;
            if (n<=limit && !witness[n]) {witness[n]=m; --remaining;}
        }
    }
    if (remaining) {std::cerr<<"uncovered offsets "<<remaining<<"\n";return 3;}
    std::ofstream file(argv[2]);
    U argmax=0, max_witness=0, last_superlinear=0, exceptions=0;
    for (U n=1; n<=limit; ++n) {
        U m=witness[n];
        if (!m || fibonacci(m,n+m)) return 4;
        file<<n<<' '<<m<<'\n';
        if (m>max_witness) {max_witness=m;argmax=n;}
        if (m>n) last_superlinear=n;
        if (m>n*(n-1)) {std::cout<<"quadratic exception "<<n<<" "<<m<<"\n";++exceptions;}
    }
    std::cout<<"checked "<<limit<<" offsets; "<<exceptions<<" exceptions; maximum witness "<<max_witness
             <<" at "<<argmax<<"; last m>n at "<<last_superlinear<<"\n";
}
