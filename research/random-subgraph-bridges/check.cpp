#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>
using Edges = std::vector<std::pair<int,int>>;
using I = int64_t;
I graphs=0, configs=0, pairs=0;
void verify(int n,const Edges& es){
 const int m=es.size(),N=1<<m; std::vector<unsigned> reachable(N);
 for(int s=0;s<N;++s){
  unsigned bits=0;
  for(int a=0;a<n;++a) {
   int mask=1<<a, old;
   do { old=mask;
    for(int i=0;i<m;++i)if(s>>i&1){auto [u,v]=es[i];int both=(1<<u)|(1<<v);if(mask&both)mask|=both;}
   }while(mask!=old);
   bits|=unsigned(mask)<<(n*a);
  }reachable[s]=bits;
 }
 std::vector<I> bridges(n*n), full(n*n), explored(n*n), conn(n*n);
 I scores=0,squares=0,queries=0;
 for(int s=0;s<N;++s){
  std::vector<int> group(n);std::iota(group.begin(),group.end(),0);
  int score=0,inspected=0,accepted=0;
  for(int i=0;i<m;++i){auto [u,v]=es[i];int x=group[u],y=group[v];if(x==y)continue;
   ++inspected;if(s>>i&1){++accepted;++score;for(int& h:group)if(h==x)h=y;}else --score;
  }
  assert(accepted<=n-1);scores+=score;squares+=score*score;queries+=inspected;
  for(int a=0;a<n;++a)for(int b=0;b<n;++b){int j=n*a+b;
   bool connected=reachable[s]>>j&1;assert(connected==(group[a]==group[b]));
   if(!connected)continue;
   ++conn[j];full[j]+=2*__builtin_popcount((unsigned)s)-m;explored[j]+=score;
   for(int i=0;i<m;++i)if((s>>i&1)&&!(reachable[s^(1<<i)]>>j&1))++bridges[j];
  }
 }
 assert(scores==0 && squares==queries && queries<=2LL*(n-1)*N);
 for(int j=0;j<n*n;++j){
  assert(bridges[j]==full[j] && full[j]==explored[j]);
  assert(bridges[j]*bridges[j]*N<=queries*conn[j]*(N-conn[j]));
  assert(2*bridges[j]*bridges[j]<=I(n-1)*N*N);
 }++graphs;configs+=N;pairs+=n*n;
}
void generate(int n,const Edges& choices,int first,Edges& cur){
 verify(n,cur);if(cur.size()==5)return;
 for(int i=first;i<(int)choices.size();++i){cur.push_back(choices[i]);generate(n,choices,i,cur);cur.pop_back();}
}
int main(){
 for(int n=1;n<=4;++n){Edges choices,cur;for(int u=0;u<n;++u)for(int v=u;v<n;++v)choices.emplace_back(u,v);generate(n,choices,0,cur);}
 Edges all;for(int u=0;u<5;++u)for(int v=u+1;v<5;++v)all.emplace_back(u,v);
 for(int mask=0;mask<(1<<all.size());++mask){Edges es;for(int i=0;i<(int)all.size();++i)if(mask>>i&1)es.push_back(all[i]);verify(5,es);}
 std::cout<<graphs<<" labeled multigraphs, "<<configs<<" graph/subgraph pairs, "<<pairs<<" ordered terminal-pair bounds and exact correlation checks passed.\n";
}
