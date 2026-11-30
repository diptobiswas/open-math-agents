#include <algorithm>
#include <vector>

extern "C" void search(int n, int d, const long long* data,
                       const long long* budget, long long root_floor, long long* output) {
    using integer = long long;
    std::vector<integer> price(d, 0), intercept, slope;
    price[0] = root_floor;
    auto marginal = [&](integer t) {
        integer total = 0, best = 0, demand = 0;
        for (int j=0; j<n; ++j) {
            if (slope[j] < 0) {
                total += demand;
                best = 0;
                demand = 0;
            } else {
                integer v = intercept[j] - t*slope[j];
                if (v > best || (v == best && slope[j] < demand)) {
                    best = v;
                    demand = slope[j];
                }
            }
        }
        return total;
    };
    for (int pass=0; pass<4; ++pass) {
        for (int i=0; i<d; ++i) {
            intercept.resize(n); slope.resize(n);
            for (int j=0; j<n; ++j) {
                const auto* row = data+j*(d+1);
                intercept[j]=row[0]; slope[j]=row[0]<0 ? -1 : row[1+i];
                for (int h=0; h<d; ++h)
                    if (h!=i) intercept[j]-=price[h]*row[1+h];
            }
            integer lo=i==0 ? root_floor : 0, hi=2000000000;
            while (lo<hi) {
                integer mid=lo+(hi-lo)/2;
                if (marginal(mid)<=budget[i]) hi=mid;
                else lo=mid+1;
            }
            price[i]=lo;
        }
    }
    std::copy(price.begin(),price.end(),output);
}
