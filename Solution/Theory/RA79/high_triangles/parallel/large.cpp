// Test whether five or six parallel components supply every signed target.
// With -DISOLATED=n, test n complete bipartite components with arbitrary signs.
#if ISOLATED == 6
#define SIX
#endif
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>
using namespace std;
#ifdef SIX
constexpr int n = 6;
#elif defined(ISOLATED)
constexpr int n = ISOLATED;
static_assert(4 <= n && n <= 5);
#else
constexpr int n = 5;
#endif
using W = array<int, n>;
int mat[n][n];
int flip(int d) { return d <= 2 ? 3 - d : 7 - d; }
bool legal(int a, int b, int c) {
  if ((a <= 2) == (b <= 2) && (a <= 2) == (c <= 2))
    return a <= 2 ? a == b && a != c : a != b || a == c;
  return true;
}
struct R {
  W x;
  int q[5]{};
  int a, i;
  R(W y, int side, int index) : x(y), a(side), i(index) {
    for (int k = 0; k < n; k++)
      q[x[k]] |= 1 << k;
  }
};
vector<R> F[2 * n];
bool target(const R &x, const R &y, int d) {
  int b = y.a;
  if (d > 2)
    return x.x[y.i] != flip(b);
  if (x.x[y.i] == b || x.x[y.i] == d)
    return false;
  if (x.q[d] & ~y.q[flip(b)])
    return false;
  if (x.q[flip(d)] & y.q[flip(d)])
    return false;
  return true;
}
bool any_order(const R &x, const R &y) {
  return target(x, y, y.a) || target(x, y, 1) || target(x, y, 2);
}
bool compatible(const R &x, const R &y) {
  if (x.i == y.i && x.a != y.a)
    return !((x.q[1] | x.q[2]) & (y.q[1] | y.q[2]));
  return any_order(x, y) && any_order(y, x);
}
bool pair_feasible(const R &a, int d, const R &b, int r) {
  if (d == r)
    return target(a, b, a.a) && target(b, a, a.a);
  return (target(a, b, a.a) || target(a, b, d)) &&
         (target(b, a, a.a) || target(b, a, r));
}
bool pairwise(const R &x, int span) {
  for (int k = 0; k < 2 * n; k++) {
    if (k % n >= span || (x.a != 3 + k / n && x.i != k % n))
      continue;
#ifdef ISOLATED
    // Each sign occurs jointly with some opposite profile, possibly different.
    if (x.a != 3 + k / n) {
      for (int d : {1, 2}) {
        bool ok = false;
        for (auto &y : F[k])
          if (target(x, y, d) && target(y, x, flip(d))) {
            ok = true;
            break;
          }
        if (!ok)
          return false;
      }
      continue;
    }
#endif
    bool ok = false;
    for (auto &y : F[k])
      if (compatible(x, y)) {
        ok = true;
        break;
      }
    if (!ok)
      return false;
  }
  return true;
}
// Only compulsory targets are required on a proper sublist.
bool signed_targets(const R &x, int span) {
  const int required = span == n ? 2 : 0;
  int a = x.a, off = (a - 3) * n;
  const R *used[n + 2];
  int sign[n + 2];
  auto rec = [&](auto &&rec, int m, int idx) -> bool {
    while (idx < span) {
      if (x.x[idx] == flip(a)) {
        bool have = false;
        for (int j = 0; j < m; j++)
          if (used[j]->i == idx)
            have = true;
        if (!have)
          break;
      }
      idx++;
    }
    if (idx == span && m >= required)
      return true;
    for (int k = (m < required ? 0 : idx); k < (m < required ? span : idx + 1);
         k++)
      for (auto &y : F[off + k]) {
        if (!any_order(y, x))
          continue;
        for (int d = 1; d <= 2; d++) {
          if (m < required && d != m + 1)
            continue;
          if (!target(x, y, d))
            continue;
          bool ok = true;
          for (int j = 0; j < m; j++)
            if (!pair_feasible(y, d, *used[j], sign[j])) {
              ok = false;
              break;
            }
          if (!ok)
            continue;
          if (m >= n + 2)
            throw runtime_error("too many targets");
          used[m] = &y;
          sign[m] = d;
          if (rec(rec, m + 1, m < required ? 0 : idx + 1))
            return true;
        }
      }
    return false;
  };
  return rec(rec, 0, 0);
}
bool fits(W &x, int k) {
  for (int j = 0; j < k; j++)
    if (!legal(x[k], mat[k][j], x[j]) || !legal(x[j], mat[j][k], x[k]))
      return false;
  return true;
}
void find_rows(int c, W &x, int i, int span) {
  if (i == span) {
    F[c].emplace_back(x, 3 + c / n, c % n);
    return;
  }
  int a = 3 + c / n;
  for (int d : {1, 2, 3, 4}) {
    if ((i == c % n) != (d == a))
      continue;
    x[i] = d;
    if (fits(x, i))
      find_rows(c, x, i + 1, span);
  }
}
bool trim(int span = n) {
  for (int c = 0; c < 2 * n; c++) {
    F[c].clear();
    if (c % n >= span)
      continue;
    W x{};
    find_rows(c, x, 0, span);
  }
  for (;;) {
    bool ch = false;
    for (int c = 0; c < 2 * n; c++) {
      if (c % n >= span)
        continue;
      auto &g = F[c];
      for (int k = 0; k < (int)g.size();)
        if (!pairwise(g[k], span) || !signed_targets(g[k], span)) {
          g[k] = g.back();
          g.pop_back();
          ch = true;
        } else
          ++k;
      if (g.empty())
        return false;
    }
    if (!ch)
      return true;
  }
}
struct Prof {
  R r; // own mark, all label bits
  W q; // target list
  int hits[3]{};
  Prof(R x, W sel) : r(x), q(sel) {
    for (int h = 0; h < 4; h++) {
      hits[1 + h % 2] |= 1 << (sel[h] + (h / 2) * n);
      // Earlier compulsory classes are all hit in the other sign.
      int mask = x.q[4 - h / 2];
      if (mask >> sel[h] & 1)
        mask &= (1 << sel[h]) - 1;
      hits[2 - h % 2] |= mask << ((h / 2) * n);
    }
  }
  int marked() const { return (r.q[4] | (r.q[3] << n)); }
};
bool comparison(const Prof &x, const Prof &y, int d) {
  if (d > 2) {
    return !(x.r.q[flip(d)] & y.r.q[d]);
  }
  return !(x.r.q[d] & (y.r.q[1] | y.r.q[2])) &&
         !(x.r.q[flip(d)] & y.r.q[flip(d)]) && !(x.hits[d] & y.marked()) &&
         !(y.hits[flip(d)] & x.marked());
}
bool reaches(const Prof &x, const Prof &y, int d) {
  if (!comparison(x, y, d))
    return false;
  if (d > 2)
    return d == y.r.a;
  // Prioritize compulsory classes and break ties by component index.
  int b = y.r.a;
  int c = x.q[2 * (b - 3) + d - 1];
  if (x.r.x[c] == flip(b)) {
    if (x.r.x[y.r.i] == flip(b) && y.r.i < c)
      return false;
  } else if (x.r.x[y.r.i] == flip(b) || y.r.i < c)
    return false;

  if ((x.hits[1] | x.hits[2]) & (1 << (y.r.i + (4 - y.r.a) * n)))
    return false;
  return !(x.r.q[d] & ~y.r.q[flip(y.r.a)]);
}
vector<Prof> G[2 * n];
bool viable(const Prof &x) {
  for (int a = 3; a <= 4; a++) {
    int off = (a - 3) * n;
    int i = x.q[(a - 3) * 2], j = x.q[(a - 3) * 2 + 1];
    int early = x.r.q[flip(a)];
    if (early && i != __builtin_ctz(early) && j != __builtin_ctz(early))
      return false;
    bool ok = false;
    for (auto &y : G[off + i])
      if (reaches(x, y, 1)) {
        for (auto &z : G[off + j])
          if (reaches(x, z, 2) &&
              (i == j || ((reaches(y, z, a) || reaches(y, z, 1)) &&
                          (reaches(z, y, a) || reaches(z, y, 2))))) {
            ok = true;
            break;
          }
        if (ok)
          break;
      }
    if (!ok)
      return false;
  }
  return true;
}
bool valid(const Prof &x) {
  for (int c = 0; c < 2 * n; c++) {
    if (x.r.a != 3 + c / n && x.r.i != c % n)
      continue;
    bool ok = false;
    for (auto &y : G[c]) {
      if (x.r.a != y.r.a) {
#ifdef ISOLATED
        if (!comparison(x, y, 1) && !comparison(x, y, 2))
#else
        if (!comparison(x, y, 1) || !comparison(x, y, 2))
#endif
          continue;
      } else {
        if (!reaches(x, y, y.r.a) && !reaches(x, y, 1) && !reaches(x, y, 2))
          continue;
        if (!reaches(y, x, x.r.a) && !reaches(y, x, 1) && !reaches(y, x, 2))
          continue;
      }
      ok = true;
      break;
    }
    if (!ok)
      return false;
  }
  return viable(x);
}
bool assigned() {
  for (int c = 0; c < 2 * n; c++) {
    G[c].clear();
    for (auto &x : F[c]) {
      int s[2] = {};
      for (int i = 0; i < n; i++)
        for (auto &y : F[i + (c / n) * n])
          for (int d : {1, 2})
            if (target(x, y, d) && any_order(y, x))
              s[d - 1] |= 1 << i;
      for (int i = 0; i < n; i++)
        if (s[0] >> i & 1)
          for (int j = 0; j < n; j++)
            if (s[1] >> j & 1) {
              W q{};
              q.fill(x.i);
              q[2 * (c / n)] = i;
              q[2 * (c / n) + 1] = j;
              G[c].emplace_back(x, q);
            }
    }
  }
  for (;;) {
    bool ch = false;
    for (auto &g : G) {
      for (int k = 0; k < (int)g.size();)
        if (!valid(g[k])) {
          g[k] = g.back();
          g.pop_back();
          ch = true;
        } else
          ++k;
      if (g.empty())
        return false;
    }
    if (!ch)
      return true;
  }
}
template <class Accept> bool ordinary(R r, Accept accept) {
  int s[4] = {};
  for (int h = 0; h < 4; h++) {
    int a = 3 + h / 2, d = 1 + h % 2;
    for (int k = 0; k < n; k++)
      if (r.x[k] != a && r.x[k] != d)
        for (auto &y : G[k + n * (h / 2)])
          if (target(r, y.r, d) && !(r.q[flip(d)] & y.r.q[flip(d)])) {
            s[h] |= 1 << k;
            break;
          }
    if (!s[h])
      return false;
  }
  bool any = false;
  for (int a = s[0]; a; a &= a - 1)
    for (int b = s[1]; b; b &= b - 1) {
      int m = ~((a & -a) | (b & -b));
      for (int c = s[2] & m; c; c &= c - 1)
        for (int d = s[3] & m; d; d &= d - 1) {
          W q{__builtin_ctz(a), __builtin_ctz(b), __builtin_ctz(c),
              __builtin_ctz(d)};
          Prof x(r, q);
          if (!viable(x))
            continue;
          bool work = true;
          for (auto &g : G) {
            bool found = false;
            for (auto &y : g)
              if (reaches(x, y, y.r.a) || reaches(x, y, 1) ||
                  reaches(x, y, 2)) {
                found = true;
                break;
              }
            if (!found) {
              work = false;
              break;
            }
          }
          if (work) {
            any = true;
            if (accept(x))
              return true;
          }
        }
    }
  return any;
}
bool mids() {
  for (int k = 0; k < n; k++) {
    bool ok = false;
    W x;
    copy(mat[k], mat[k] + n, x.begin());
    for (int a : {3, 4}) {
      x[k] = a;
      bool pass = true;
      for (int j = 0; j < n; j++)
        if (!fits(x, j))
          pass = false;
      if (!pass)
        continue;
      if (ordinary(R(x, 0, -1),
                   [&](auto &y) {
                     for (auto &g : G) {
                       bool work = false;
                       for (auto &z : g)
                         if (comparison(z, y, z.r.x[k])) {
                           work = true;
                           break;
                         }
                       if (!work)
                         return false;
                     }
                     ok = true;
                     return true;
                   }) &&
          ok)
        break;
    }
    if (!ok)
      return false;
  }
  return true;
}
vector<Prof> P;
void genrows(W &x, int i) {
  if (i == n) {
    ordinary(R(x, 0, -1), [&](const Prof &y) {
      P.push_back(y);
      return false;
    });
    return;
  }
  for (int d : {1, 2, 3, 4}) {
    x[i] = d;
    if (fits(x, i))
      genrows(x, i + 1);
  }
}
int N, cnt;
void generate() {
  P.clear();
  for (auto &g : G)
    for (auto &x : g)
      P.push_back(x);
  cnt = P.size();
  W x;
  genrows(x, 0);
  N = P.size();
}
long counts[8] = {};
#define each(i, b) for (int i = (b)._Find_first(); i < M; i = (b)._Find_next(i))
template <int M> struct Arc {
  using B = bitset<M>;
  // Ordinary comparisons, ordered comparisons, active profiles, end classes and
  // middle options.
  B edge[M][5], T[M][5], S, E[2 * n], mid[n];
  bool flag(int i, int j) {
    auto &a = P[i].r, &b = P[j].r;
    if (a.a != b.a && a.i == b.i)
#ifdef ISOLATED
      return edge[i][1][j] || edge[i][2][j];
#else
      return edge[i][1][j] && edge[i][2][j];
#endif
    if (a.a == b.a && a.i != b.i)
      return true;
    return edge[i][b.a][j];
  }
  bool incompatible(int i, int j) {
    return !T[i][1][j] && !T[i][2][j] && !T[i][P[j].r.a][j];
  }
  int cls(int i) { return (P[i].r.a - 3) * n + P[i].r.i; }
  bool viable(int i, const B &must) {
    auto &f = P[i];
    for (int k = 0; k < n; k++)
      if ((edge[i][f.r.x[k]] & mid[k] & S).none())
        return false;
    for (int k = 0; k < 2 * n; k++)
      if (((T[i][1] | T[i][2] | T[i][3 + k / n]) & E[k]).none())
        return false;
    each(j, must) if (incompatible(i, j)) return false;
    for (int b = 0; b < 2; b++) {
      int u = f.q[2 * b] + n * b, v = f.q[2 * b + 1] + n * b;
      auto A = E[u] & T[i][1], D = E[v] & T[i][2];
      bool pair = false;
      each(j, A) {
        each(k, D) if ((T[j][3 + b][k] || T[j][1][k]) &&
                       (T[k][3 + b][j] || T[k][2][j])) {
          pair = true;
          break;
        }
        if (pair)
          break;
      }
      if (!pair)
        return false;
    }
    return true;
  }
  void init() {
    for (int i = 0; i < N; i++) {
      S.set(i);
      if (i < cnt)
        E[cls(i)].set(i);
      auto &x = P[i].r.x;
      for (int k = 0; k < n; k++) {
        bool ok = x[k] >= 3;
        for (int j = 0; j < n; j++)
          if (j != k && x[j] != mat[k][j])
            ok = false;
        if (ok)
          mid[k].set(i);
      }
      for (int j = 0; j < N; j++)
        for (int d : {1, 2, 3, 4})
          if (comparison(P[i], P[j], d)) {
            edge[i][d].set(j);
            if (j < cnt && reaches(P[i], P[j], d))
              T[i][d].set(j);
          }
    }
  }
  bool trim(bool sat) {
    while (true) {
      bool ch = false;
      B must;
      for (auto &e : E) {
        e &= S;
        if (e.none())
          return false;
        if (e.count() == 1)
          must |= e;
      }
      for (int k = 0; k < n; k++)
        if ((S & mid[k]).none())
          return false;
      for (auto &g : E)
        each(i, g) {
          bool ok = true;
          for (auto &h : E) {
            bool yes = false;
            each(j, h) if (flag(i, j) && flag(j, i) && !incompatible(i, j) &&
                           !incompatible(j, i)) {
              yes = true;
              break;
            }
            if (!yes) {
              ok = false;
              break;
            }
          }
          each(j, must) if (!flag(i, j) || !flag(j, i) || incompatible(i, j) ||
                            incompatible(j, i)) {
            ok = false;
            break;
          }
          if (!ok)
            g.reset(i), ch = true;
        }
      each(i, S) {
        if ((i < cnt && !E[cls(i)][i]) || !viable(i, must)) {
          S.reset(i);
          ch = true;
        }
      }
      if (S.none())
        return false;
      if (!ch && sat) {
        // At a red edge, impose legal comparisons to each chosen target.
        vector<array<B, 5>> inverse(cnt);
        each(i, S) for (int d : {1, 2, 3, 4}) each(k, T[i][d]) inverse[k][d]
            .set(i);
        each(i, S) {
          for (int d : {1, 2}) {
            B allowed = edge[i][d];
            for (int h = 0; h < 4; h++) {
              int a = 3 + h / 2, r = 1 + h % 2;
              auto m = T[i][r] & E[P[i].q[h] + n * (h / 2)];
              B forbidden = allowed;
              each(k, m) {
                forbidden &= ~inverse[k][a];
                if (r != d)
                  forbidden &= ~inverse[k][d];
                if (forbidden.none())
                  break;
              }
              allowed &= ~forbidden;
            }
            B gone = edge[i][d] & ~allowed;
            each(j, gone) edge[j][flip(d)].reset(i), ch = true;
            edge[i][d] = allowed;
          }
          // Delete edges lacking any required ordinary witness.
          for (int d : {1, 3}) {
            B allowed = edge[i][d];
            for (int a : {1, 2, 3, 4})
              for (int b : {1, 2, 3, 4})
                if (legal(d, b, a)) {
                  B forbidden = allowed;
                  each(k, edge[i][a]) {
                    forbidden &= ~edge[k][flip(b)];
                    if (forbidden.none())
                      break;
                  }
                  allowed &= ~forbidden;
                }
            B gone = edge[i][d] & ~allowed;
            each(j, gone) edge[j][flip(d)].reset(i), ch = true;
            edge[i][d] = allowed;
          }
        }
      }
      if (!ch)
        return true;
      each(i, S) for (int d : {1, 2, 3, 4}) {
        edge[i][d] &= S;
        T[i][d] &= edge[i][d];
      }
    }
  }
};
template <int M> bool unresolved() {
  if (N > M) {
    if constexpr (M < 8192)
      return unresolved<M * 2>();
    else
      throw runtime_error("too many profiles");
  }
  auto a = make_unique<Arc<M>>();
  a->init();
  if (!a->trim(false))
    return false;
  counts[6]++;
  if (!a->trim(true))
    return false;
  counts[7]++;
  return true;
}
void process() {
  counts[0]++;
  if (!trim())
    return;
  counts[1]++;
  if (!assigned())
    return;
  counts[2]++;
  if (!mids())
    return;
  counts[3]++;
  generate();
  counts[4] += N;
  counts[5] = max(counts[5], (long)N);
  if (unresolved<128>()) {
    for (auto &r : mat)
      for (auto d : r)
        cout << d << ' ';
    cout << endl;
  }
}
bool canon(int N) {
  W perm{};
  for (int i = 0; i < n; i++)
    perm[i] = i;
  do {
    for (int r = 0; r < 4; r++) {
      int cmp = 0;
      for (int j = 1; j < N && !cmp; j++)
        for (int i = 0; i < j && !cmp; i++) {
          int d = mat[perm[i]][perm[j]];
          if (r & (d <= 2 ? 1 : 2))
            d = flip(d);
          cmp = d - mat[i][j];
          if (!cmp) {
            d = mat[perm[j]][perm[i]];
            if (r & (d <= 2 ? 1 : 2))
              d = flip(d);
            cmp = d - mat[j][i];
          }
        }
      if (cmp < 0)
        return false;
    }
  } while (next_permutation(perm.begin(), perm.begin() + N));
  return true;
}
bool choose(int k, int i, int N, W &h, W &l) {
  if (i == N)
    return true;
  if (i == k) {
    h[i] = 3;
    l[i] = 4;
    return fits(h, i) && fits(l, i) && choose(k, i + 1, N, h, l);
  }
  for (int c = 0; c < 5; c++) {
    h[i] = (c == 1 || c == 2) ? c : 4;
    l[i] = (c == 3 || c == 4) ? c - 2 : 3;
    if (fits(h, i) && fits(l, i) && choose(k, i + 1, N, h, l))
      return true;
  }
  return false;
}

#ifdef SIX
// Save the possible five-element restrictions, including all relabellings.
vector<array<W, n>> prefixes;
using Key = unsigned long long;
constexpr int capacity = 1 << 25;
Key table[capacity];
int stored = 0;
bool cache(const W &perm, int r, bool insert) {
  Key x = 1;
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < 5; j++)
      if (i != j) {
        int d = mat[perm[i]][perm[j]];
        if (r & (d <= 2 ? 1 : 2))
          d = flip(d);
        x = 4 * x + d - 1;
      }
  int j = (x * 11400714819323198485ull) >> (64 - 25);
  while (table[j] && table[j] != x)
    j = (j + 1) & (capacity - 1);
  if (insert && !table[j]) {
    if (++stored >= capacity)
      throw runtime_error("full hash table");
    table[j] = x;
  }
  return table[j] != 0;
}
void save() {
  if (!trim(5))
    return;
  array<W, n> m{};
  for (int i = 0; i < 5; i++)
    copy(mat[i], mat[i] + 5, m[i].begin());
  prefixes.push_back(m);
  W perm{0, 1, 2, 3, 4, 5};
  do
    for (int r = 0; r < 4; r++)
      cache(perm, r, true);
  while (next_permutation(perm.begin(), perm.begin() + 5));
}
bool hereditary() {
  for (int k = 0; k < 5; k++) {
    W perm{0, 1, 2, 3, 4, 5};
    perm[k] = 5;
    if (!cache(perm, 0, false))
      return false;
  }
  return true;
}
#endif
int stats[8][3];
bool initial(int k) {
  stats[k][0]++;
#ifdef SIX
  if (k == 6 && !hereditary())
    return false;
#endif
  if (!canon(k))
    return false;
  stats[k][1]++;
  W h, l;
  for (int i = 0; i < k; i++)
    if (!choose(i, 0, k, h, l))
      return false;
  stats[k][2]++;
  return true;
}
bool triangle(int i, int j) {
  for (int k = 0; k < i; k++) {
    if (!legal(mat[i][j], mat[j][k], mat[i][k]) ||
        !legal(mat[i][k], mat[k][j], mat[i][j]) ||
        !legal(mat[j][i], mat[i][k], mat[j][k]) ||
        !legal(mat[j][k], mat[k][i], mat[j][i]) ||
        !legal(mat[k][i], mat[i][j], mat[k][j]) ||
        !legal(mat[k][j], mat[j][i], mat[k][i]))
      return false;
  }
  return true;
}
void enumerate(int i, int j, int N) {
  if (i == j) {
    if (!initial(j + 1))
      return;
    if (j + 1 == N) {
#ifdef SIX
      if (N == 5)
        save();
      else
#endif
        process();
    } else
      enumerate(0, j + 1, N);
    return;
  }
  for (int a : {1, 2, 3, 4})
    for (int b : {1, 2, 3, 4}) {
      if (a == b && a >= 3)
        continue;
      mat[i][j] = a;
      mat[j][i] = b;
      if (triangle(i, j))
        enumerate(i + 1, j, N);
    }
}

int main() {
  enumerate(0, 1, min(n, 5));
#ifdef SIX
  cout << prefixes.size() << " " << stored << endl;
  for (auto &m : prefixes) {
    for (int i = 0; i < 5; i++)
      copy(m[i].begin(), m[i].begin() + 5, mat[i]);
    enumerate(0, 5, n);
  }
#endif
  for (int i = 2; i <= n; i++)
    cout << i << " " << stats[i][0] << " " << stats[i][1] << " " << stats[i][2]
         << "\n";
  for (long v : counts)
    cout << v << " ";
  cout << endl;
  if (counts[7])
    throw runtime_error("unresolved case");
}
