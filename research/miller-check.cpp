#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using U=std::uint64_t;
using Wide=__uint128_t;
U power(U a,U b,U n){U r=1;while(b){if(b&1)r=Wide(r)*a%n;a=Wide(a)*a%n;b>>=1;}return r;}
bool prime(U n){
 if(n<2)return false;
 for(U p:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n%p==0)return n==p;}
 U d=n-1;int r=0;while(d%2==0){d/=2;++r;}
 for(U a:{2,325,9375,28178,450775,9780504,1795265022}){
  if(a%n==0)continue;U x=power(a%n,d,n);if(x==1||x==n-1)continue;
  bool ok=false;for(int j=1;j<r;++j){x=Wide(x)*x%n;if(x==n-1){ok=true;break;}}if(!ok)return false;
 }return true;
}
std::vector<unsigned> seq; U rects=0, direct=0;
void check(unsigned lo,unsigned hi,unsigned a,unsigned b){
 if(lo>hi||a>b||lo>b||lo+a>=seq.size())return;
 unsigned maxIdx=seq.size()-1;hi=std::min(hi,maxIdx-a); b=std::min(b,maxIdx-lo);
 ++rects;
 if(seq[lo+a]+1>=seq[hi]+seq[b])return;
 if((U(hi-lo)+1)*(b-a+1)<=2048){
  for(unsigned i=lo;i<=hi;++i){unsigned last=std::min(b,maxIdx-i),start=std::max(a,i);if(start>last)continue;
   direct+=last-start+1;for(unsigned j=start;j<=last;++j)if(seq[i+j]+1<seq[i]+seq[j]){std::cout<<"COUNTEREXAMPLE "<<seq[i]<<' '<<seq[i+j]<<' '<<j+1<<' '<<seq[j]<<std::endl;std::exit(0);}}
  return;
 }
 if(hi-lo>b-a){unsigned mid=(lo+hi)/2;check(lo,mid,a,b);check(mid+1,hi,a,b);}
 else{unsigned mid=(a+b)/2;check(lo,hi,a,mid);check(lo,hi,mid+1,b);}
}
int main(int argc,char**argv){int N=std::atoi(argv[1]);std::vector<bool> ok(N+1,true);
 for(int p=2;p<=4000;p++)if(prime(p)){
  int period=p==2?4:p;
  for(int r=0;r<period;++r)if(((U(r)*(r?r-1:0)+4)/2)%p==0){for(int j=r;j<=N;j+=period)if((U(j)*(j?j-1:0)+4)/2!=unsigned(p))ok[j]=false;}
 }
 for(int i=1;i<=N;++i)if(ok[i]&&prime((U(i)*(i-1)+4)/2))seq.push_back(i);
 if(argc>=3){std::ofstream out(argv[2]);for(auto i:seq)out<<i<<"\n";}
 std::cout<<"indices "<<seq.size()<<" last "<<seq.back()<<std::endl;
 check(1,seq.size()-1,1,seq.size()-1);std::cout<<"all intervals through "<<N<<" pass; rectangles "<<rects<<" individual comparisons "<<direct<<std::endl;
}
