#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

// Independent replay of the definition against all earlier products.
int main(int argc,char**argv){
    if(argc!=2) return 1;
    std::ifstream input(argv[1]); std::vector<int> terms; int i,v;
    while(input>>i>>v) { if(i!=int(terms.size()+1) || v<1)return 1;terms.push_back(v); }
    if(terms.size()<2)return 1;
    auto limit=*std::max_element(terms.begin(),terms.end());
    if(limit>40000)return 1;
    std::vector<bool> seen(std::uint64_t(limit)*limit+1);
    for(size_t step=0;step<terms.size();++step){
        int x=step<2?1:terms[step-2]+1;
        for(;;++x){
            if(x>terms[step])return 2;
            bool ok=true;
            for(size_t j=1-step%2;j<step;j+=2){
                if(seen[std::uint64_t(x)*terms[j]]) {ok=false;break;}
            }
            if(ok) break;
        }
        if(x!=terms[step])return 3;
        for(size_t j=1-step%2;j<step;j+=2)seen[std::uint64_t(x)*terms[j]]=true;
    }
    std::cout<<"direct replay passed for "<<terms.size()<<" terms\n";
}
