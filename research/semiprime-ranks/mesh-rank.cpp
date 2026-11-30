#define main initial_scan_program_main
#include "low.cpp"
#undef main
int main(){
    init();std::ifstream in("mesh-queries.txt");std::ofstream out("mesh-ranks.txt");
    U x;while(in>>x)out<<x<<" "<<rankat(x)<<"\n";
}
