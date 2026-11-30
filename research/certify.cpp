#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

// An active generator is a product of powers of earlier generators. Active
// generators have pairwise disjoint prime support. The inactive remainders
// retain their old side. row[n] is the row part in the resulting exact tiling.
int main(int argc,char**argv) {
    if (argc!=3 && argc!=4) return 1;
    int bound=std::atoi(argv[1]), steps=std::atoi(argv[2]);
    bool printTerms=argc==3;
    if (bound<2 || bound>100000000 || steps<2) return 1;
    std::vector<int> smallest(bound+1), atom(bound+1), row(bound+1,1);
    std::vector<unsigned char> owner(bound+1,1);
    std::array<std::vector<unsigned char>,2> selected;
    for (auto& v:selected) v.resize(bound+1);
    // A linked list of transfers for each prime, used only to find concrete collisions.
    struct Link { int value,side,next,child; }; std::vector<Link> transfers;
    std::vector<int> first(bound+1,-1);
    for(int p=2;p<=bound;++p) if(smallest[p]==0) {
        atom[p]=p;
        for(int n=p;n<=bound;n+=p) if(!smallest[n])smallest[n]=p;
    }
    std::array<int,2> last{0,0}; int gap=1, skippedRepresented=0, skippedCollisions=0;
    std::array<int,2> waiting{0,0}; int firstPatternFailure=0;
    for(int step=0;step<steps;++step) {
        int side=step%2, other=1-side, n=last[side]+1;
        for( ;n<=bound;++n) {
            int mine=side==0?row[n]:n/row[n];
            if(mine==n) break;
            if(selected[0][row[n]] && selected[1][n/row[n]]) { ++skippedRepresented; continue; }
            int remaining=n; bool movable=mine==1 && n>last[other];
            while(movable && remaining>1) {
                int g=atom[smallest[remaining]];
                if(remaining%g || owner[g]==side) movable=false;
                else remaining/=g;
            }
            if(!movable) {
                bool blocked=false;
                for(int x=n;x>1 && !blocked;) {
                    int p=smallest[x];
                    for(int j=first[p];j>=0 && !blocked;j=transfers[j].next) {
                        auto [h,s,next,child]=transfers[j];
                        if(s!=side || !selected[side][h])continue;
                        for(int d : {child,std::gcd(h,n)}) {
                            if(n%d || h%d) continue;
                            int y=h/d,z=n/d;
                            if(selected[other][y] && selected[other][z] && h!=n && std::int64_t(n)*y==std::int64_t(h)*z) blocked=true;
                        }
                    }
                    do {x/=p;}while(x%p==0);
                }
                if(!blocked) {std::cerr<<"uncertified skip at step "<<step+1<<" candidate "<<n<<" gap "<<gap<<" previous "<<last[0]<<' '<<last[1]<<'\n';return 2;}
                ++skippedCollisions;continue;
            }
            for(std::int64_t v=n;v<=bound;v*=n) {
                for(int m=v;m<=bound;m+=v) {
                    int donorPart=side==0?m/row[m]:row[m];
                    if(donorPart%n) { std::cerr<<"invalid transfer at "<<m<<'\n'; return 4; }
                    if(side==0)row[m]*=n; else row[m]/=n;
                }
            }
            for(int x=n;x>1;) {
                int p=smallest[x];
                transfers.push_back({n,side,first[p],atom[p]}); atom[p]=n;first[p]=int(transfers.size())-1;
                do {x/=p;}while(x%p==0);
            }
            owner[n]=side;break;
        }
        if(n>bound) {std::cerr<<"value limit at step "<<step+1<<'\n';return 3;}
        last[side]=n; selected[side][n]=1;
        if(step>=3 && waiting[1] && n!=waiting[1] && waiting[0]!=waiting[1] && !firstPatternFailure)firstPatternFailure=step+1;
        waiting[1]=gap;waiting[0]=n;
        while(gap<=bound && selected[0][row[gap]] && selected[1][gap/row[gap]])++gap;
        if(printTerms) std::cout<<step+1<<' '<<n<<'\n';
    }
    std::cerr<<"certified terms "<<steps<<" last row "<<last[0]<<" last column "<<last[1]<<" first absent "<<gap<<" represented skips "<<skippedRepresented
        <<" other collision certificates "<<skippedCollisions<<" first two-step failure "<<firstPatternFailure<<'\n';
}
