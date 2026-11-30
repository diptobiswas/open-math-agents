#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <gmpxx.h>
using I=std::int64_t;
using W=__int128_t;
constexpr int K=14;
using Poly=std::array<I,K+1>; // descending powers, leading coefficient one
using Block=std::array<std::array<int,K>,K>;
struct Record {mpq_class best=-1; I floor=-1; unsigned first=0,count=0,units=0;};
std::array<Record,27> record;
int limit;
static mpz_class big(W v) {
    assert(v>=0); static_assert(sizeof(unsigned long)==8); auto lo=static_cast<unsigned long>(v);
    auto hi=static_cast<unsigned long>(v>>64);
    return (mpz_class(hi)<<64)+lo;
}
static Poly bordered(const Poly& prev,const Block& b,int k) {
    Poly res{};res[0]=1;
    std::array<I,K> w{},next{},mu{};
    for(int i=1;i<k;i++) w[i]=b[i][0];
    for(int t=0;t<k-1;t++){
        I sum=0;for(int i=1;i<k;i++)sum+=b[0][i]*w[i];
        mu[t]=sum;
        if(t+2>=k)break;
        for(int i=1;i<k;i++){I s=0;for(int j=1;j<k;j++)s+=b[i][j]*w[j];next[i]=s;}
        w=next;
    }
    for(int j=1;j<=k;j++){
        W v=W(prev[j])-W(b[0][0])*prev[j-1];
        for(int i=0;i<=j-2;i++)v-=W(prev[i])*mu[j-2-i];
        res[j]=I(v);assert(W(res[j])==v);
    }
    return res;
}
static void measure(unsigned mask,int n,const Poly& p,const Poly& q) {
    int k=(n+1)/2,l=n/2;
    if(!p[k]||!q[l])return;
    auto part=[](const Poly& a,int s){W c=a[s],b=s?a[s-1]:0,d=s>=2?a[s-2]:0;return std::pair<W,W>{b*b-2*c*d,c*c};};
    auto [ap,aq]=part(p,k);auto [bp,bq]=part(q,l);assert(ap>=0&&bp>=0);
    auto &r=record[n];r.units++;
    W low=ap/aq+bp/bq;
    if(low+2<=r.floor)return; // score < low+2, while the record is at least its floor
    mpq_class x(big(ap),big(aq)),y(big(bp),big(bq));x.canonicalize();y.canonicalize();
    mpq_class score=x+y;
    if(score>r.best){
        r.best=score;r.first=mask;r.count=1;
        W f=low+(score>=mpq_class(big(low+1))?1:0);r.floor=I(f);assert(W(r.floor)==f);
    }else if(score==r.best) r.count++;
}
static void visit(int n,unsigned mask,const Poly& prevP,const Poly& prevM) {
    auto bit=[mask](int j)->int{return (mask>>j)&1;};
    Block a{},b{};int k=(n+1)/2,l=n/2;
    for(int i=0;i<k;i++)for(int j=0;j<k;j++){
        int x=bit(std::abs(i-j));
        // Coordinate on e_i+e_{n-1-i}; an odd board has a final singleton.
        a[i][j]=x+((2*j==n-1)?0:bit(n-1-i-j));
        if(i<l && j<l)b[i][j]=x-bit(n-1-i-j);
    }
    Poly p=bordered(prevP,a,k),q=l?bordered(prevM,b,l):prevM;
    measure(mask,n,p,q);
    if(n+2<=limit) for(unsigned c=0;c<4;c++) visit(n+2,mask|(c<<n),p,q);
}
int main(int argc,char**argv){
    if(argc!=2 || (limit=std::atoi(argv[1]))<2 || limit>26)return 2;
    Poly one{};one[0]=1;
    for(unsigned m=0;m<2;m++)visit(1,m,one,one);
    for(unsigned m=0;m<4;m++)visit(2,m,one,one);
    for(int n=1;n<=limit;n++){
        auto &r=record[n];
        std::cout<<n<<" "<<r.count<<" "<<r.best<<" "<<r.first<<" "<<r.units<<"\n";
    }
}
