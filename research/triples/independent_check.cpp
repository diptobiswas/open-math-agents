#include <cstdint>
#include <iostream>
#include <vector>
#include <string>

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const int bound = std::stoi(argv[1]);
    if (bound < 15 || bound > 1000000000) return 2;
    // The published catalogue limits all coefficients and starting totals to small integers.
    std::vector<std::uint64_t> covered((bound + 64) / 64);
    long long a,b,c,d,r,n,m,k,rows=0;
    while (std::cin >> a >> b >> c >> d >> r >> n >> m >> k) {
        if (a<1 || b<1 || c<1 || a>9000 || b>9000 || c>9000 ||
            d<1 || d>450 || r<1 || r>d || a+b+c!=m || a*b*c!=d*d*d) return 3;
        if (a*r%d || b*(r+1)%d || c*(r+2)%d ||
            a*r/d+b*(r+1)/d+c*(r+2)/d!=n || n%m!=k) return 4;
        for (auto j=n;j<=bound;j+=m) covered[j/64] |= std::uint64_t(1) << (j%64);
        ++rows;
    }
    if (!std::cin.eof() || rows != 32324) return 5;
    int gaps=0;
    for (int j=15;j<=bound;++j) if (!(covered[j/64] >> (j%64) & 1)) {
        if (gaps<20) std::cout<<"Missing "<<j<<"\n";
        ++gaps;
    }
    std::cout<<rows<<" verified progressions; "<<gaps<<" missing totals in [15,"<<bound<<"]\n";
    return gaps!=0;
}
