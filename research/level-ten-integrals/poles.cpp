#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

struct Test {
  static constexpr int slots = 7;
  int mod;
  vector<int> inverse;
  array<array<int, 7>, 7> denominator{};
  array<array<array<int, 6>, 7>, 7> logTerm{};

  int reduce(int64_t x) const {
    int v = x % mod;
    return v < 0 ? v + mod : v;
  }
  explicit Test(int prime) : mod(prime), inverse(prime) {
    inverse[1] = 1;
    for (int i = 2; i < mod; ++i)
      inverse[i] = reduce(-int64_t(mod / i) * inverse[mod % i]);
    int r = 0;
    while (r < mod && reduce(int64_t(r) * r) != 5)
      ++r;
    if (r == mod)
      exit(2);
    array<int, 7> root{0,
                       1,
                       mod - 1,
                       reduce(int64_t(1 + r) * inverse[2]),
                       reduce(int64_t(1 - r) * inverse[2]),
                       reduce(-2 + r),
                       reduce(-2 - r)};
    for (int s = 0; s < slots; ++s) {
      auto &Q = denominator[s];
      Q[0] = 1;
      for (int j = 0; j < slots; ++j)
        if (j != s) {
          int v = inverse[reduce(root[s] - root[j])];
          for (int k = 6; k > 0; --k)
            Q[k] = reduce(Q[k] + int64_t(v) * Q[k - 1]);
        }
      for (int j = 0; j < slots; ++j)
        if (j != s) {
          int v = inverse[reduce(root[s] - root[j])];
          auto &term = logTerm[s][j];
          term[0] = v;
          for (int k = 1; k < 6; ++k)
            term[k] = reduce(int64_t(v) * (Q[k] - term[k - 1]));
        }
    }
  }
  bool zeroResidue(int s, int order, const array<int, 7> &exp) const {
    if (order == 1)
      return false;
    const auto &Q = denominator[s];
    array<int, 6> T{};
    for (int l = 0; l < 6; ++l) {
      int64_t sum = 0;
      for (int j = 0; j < slots; ++j)
        sum += int64_t(exp[j]) * logTerm[s][j][l];
      T[l] = reduce(sum);
    }
    // Rolling coefficients of the Taylor expansion after removing the pole.
    array<int, 7> u{};
    u[0] = 1;
    for (int n = 1; n < order; ++n) {
      int64_t sum = 0;
      for (int l = 1; l <= min(n, 6); ++l)
        sum += int64_t(u[(n - l) % 7]) * (T[l - 1] - (n - l) * Q[l]);
      u[n % 7] = reduce(int64_t(reduce(sum)) * inverse[n]);
    }
    return u[(order - 1) % 7] == 0;
  }
  bool possible(int a, int b, int c) const {
    array<int, 7> exp{-1 - a - b - c, a, a, b, b, c, c};
    int first = -1;
    for (int j = 0; j < slots; ++j)
      if (exp[j] < 0 && (first == -1 || exp[j] > exp[first]))
        first = j;
    if (first >= 0 && !zeroResidue(first, -exp[first], exp))
      return false;
    for (int j = 0; j < slots; ++j)
      if (j != first && exp[j] < 0 && !zeroResidue(j, -exp[j], exp))
        return false;
    return true;
  }
};
bool known(int a, int b, int c) {
  if (b == 0 && c == 0 && ((a > 0 && a % 2 == 1) || (a < 0 && a % 2 == 0)))
    return true;
  if (a == 0 && b + c == -1 && ((b < 0 && b % 2 == 0) || (c < 0 && c % 2 == 0)))
    return true;
  static const array<array<int, 3>, 8> extra{{{1, -4, 0},
                                              {0, 2, 1},
                                              {-4, 1, 2},
                                              {2, 0, -4},
                                              {0, -5, 1},
                                              {1, 3, 0},
                                              {-5, 0, 3},
                                              {3, 1, -5}}};
  return find(extra.begin(), extra.end(), array<int, 3>{a, b, c}) !=
         extra.end();
}
int main(int argc, char **argv) {
  if (argc == 5 && string(argv[1]) == "--triple") {
    int a = stoi(argv[2]), b = stoi(argv[3]), c = stoi(argv[4]);
    if (max({abs(a), abs(b), abs(c)}) > 4000)
      return 2;
    cout << (Test(65521).possible(a, b, c) && Test(104729).possible(a, b, c))
         << endl;
    return 0;
  }
  if (argc != 2)
    return 2;
  int N = stoi(argv[1]);
  if (N < 1 || N > 4000)
    return 2;
  Test one(65521), two(104729);
  int64_t total = 0, listed = 0, other = 0;
  for (int a = -N; a <= N; ++a)
    for (int b = -N; b <= N; ++b)
      for (int c = -N; c <= N; ++c) {
        bool member = known(a, b, c);
        bool passes = one.possible(a, b, c) && two.possible(a, b, c);
        if (!passes && member) {
          cerr << "Rejected listed triple " << a << " " << b << " " << c
               << endl;
          return 3;
        }
        if (passes && !member) {
          ++other;
          cout << "candidate " << a << " " << b << " " << c << endl;
        }
        ++total;
        listed += member;
      }
  cout << "tested " << total << " triples in [-" << N << "," << N
       << "]^3, listed " << listed << ", unlisted survivors " << other << endl;
}
