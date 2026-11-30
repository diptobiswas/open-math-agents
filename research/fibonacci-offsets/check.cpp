#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
using U = std::uint64_t;

struct Matrix { U a, b, c, d; };

Matrix product(Matrix x, Matrix y, U mod) {
    return {(x.a*y.a+x.b*y.c)%mod, (x.a*y.b+x.b*y.d)%mod,
            (x.c*y.a+x.d*y.c)%mod, (x.c*y.b+x.d*y.d)%mod};
}

U fib(U k, U d) {
    Matrix result{1,0,0,1}, q{1,1,1,0};
    while (k) {
        if (k%2) result=product(result,q,d);
        q=product(q,q,d);
        k/=2;
    }
    return result.b;
}

int main(int argc,char** argv) {
    if (argc!=2) return 1;
    std::ifstream in(argv[1]);
    U n,m,last=0,idx=0,maxm=0,arg=0;
    while(in>>n>>m) {
        if(n!=++idx || n>20000000 || !m || m>2*20000000 || fib(m,m+n)!=0) return 2;
        if(m>n) {
            // Verify minimality directly for each candidate exception to the linear bound.
            for(U k=1;k<m;++k) if(fib(k,n+k)==0) return 3;
            last=n;
        }
        if(m>maxm) {maxm=m;arg=n;}
    }
    if (!in.eof() || !idx) return 4;
    std::cout<<"verified "<<idx<<" witnesses; last offset with least witness greater than offset "
             <<last<<"; largest supplied witness "<<maxm<<" at "<<arg<<"\n";
}
