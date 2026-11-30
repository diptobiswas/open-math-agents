#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;

int main(int argc, char **argv) {
  if (argc != 3) return 2;
  const int terms = stoi(argv[1]), limit = stoi(argv[2]);
  vector<uint16_t> factor(limit + 1);
  vector<uint8_t> omega(limit + 1);
  vector<bool> used(limit + 1);
  for (int p = 2; 1LL * p * p <= limit; ++p) {
    if (factor[p]) continue;
    for (int j = p*p; j <= limit; j += p) if (!factor[j]) factor[j] = p;
  }
  for (int n = 2; n <= limit; ++n) {
    const int p = factor[n] ? factor[n] : n;
    omega[n] = omega[n/p] + (n/p % p != 0);
  }
  vector<vector<int>> cursor(16, vector<int>(10001));
  ifstream published("bfile");
  int refI, refV, matches = 0, last = 0, biggest = 2;
  used[1] = used[2] = true;
  int value = 1;
  for (int i = 1; i <= terms; ++i) {
    if (i == 2) value = 2;
    if (i > 2) {
      int prev = value, best = limit + 1;
      const int w = omega[prev];
      for (int rem = prev; rem > 1;) {
        const int p = factor[rem] ? factor[rem] : rem;
        do { rem /= p; } while (rem % p == 0);
        int k = (p <= 10000) ? max(p,cursor[w][p]) : p;
        while (k < best && (omega[k] == w || used[k])) k += p;
        if (p <= 10000) cursor[w][p] = k;
        best = min(best,k);
      }
      if (best > limit) { cerr << "Exceeded table at " << i << endl; return 3; }
      value = best; used[value] = true;
    }
    if (published >> refI >> refV) {
      if (refI != i || refV != value) { cerr << "Reference mismatch " << i << endl; return 4; }
      ++matches;
    }
    if (value == i) { last = i; cout << "fixed " << i << endl; }
    biggest = max(biggest,value);
  }
  cout << "terms " << terms << " reference " << matches << " last_fixed " << last << " max " << biggest << endl;
}
