// A five-vertex path together with ORD - 2 isolated edges.
// Uses the mark and profile tests of ../parallel/large.cpp.
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <unordered_set>
#include <vector>
using namespace std;
#ifndef ORD
#define ORD 4
#endif
constexpr int n = ORD;
static_assert(n == 4 || n == 5);
// Classes 0..n-1 are high leaves, n..2n-1 low, C is the high centre.

constexpr int C = 2 * n, NC = C + 1;
using W = array<int, n>;
int mat[n][n];
int flip(int d) { return d <= 2 ? 3 - d : 7 - d; }
bool legal(int d, int b, int a) {
  if ((d <= 2) == (b <= 2) && (d <= 2) == (a <= 2))
    return d <= 2 ? d == b && d != a : d != b || d == a;
  return true;
}
// A mark row. For ordinary rows outside the generic lists, only x and m are used.
struct R {
  W x;
  int b, k, id;
  int m[5]{};
  R(W w, int c) : x(w), b(c < n || c == C ? 3 : 4), k(c == C ? n : c % n), id(c) {
    for (int i = 0; i < n; i++)
      m[x[i]] |= 1 << i;
  }
};
vector<R> F[NC];
bool fits(W &x, int i) {
  for (int j = 0; j < i; j++)
    if (!legal(x[i], mat[i][j], x[j]) || !legal(x[j], mat[j][i], x[i]))
      return false;
  return true;
}
void find(int c, W &x, int k, int span) {
  if (k == span) {
    F[c].emplace_back(x, c);
    return;
  }
  for (int d : {1, 2, 3, 4}) {
    if (c == C) {
      if (k < 2 && d != 3 && d != 2 - k)
        continue;
      if (k >= 2 && d == 3)
        continue;
    } else {
      if ((k == c % n) != (d == 3 + c / n))
        continue;
      if (k < 2 && c % n < 2 && k != c % n && (c < n ? d > 2 : d != 3))
        continue;
    }
    x[k] = d;
    if (fits(x, k))
      find(c, x, k + 1, span);
  }
}
bool mixed(int a, int b) {
  if (a == C || b == C)
    return min(a, b) >= n && min(a, b) < n + 2;
  return abs(a - b) == n;
}
int fixed(int a, int b) {
  if (a == C && (b == n || b == n + 1))
    return b - n + 1;
  if (b == C && (a == n || a == n + 1))
    return n + 2 - a;
  if (a == n && b == n + 1)
    return 1;
  if (a == n + 1 && b == n)
    return 2;
  return 0;
}
bool labels(const R &x, const R &y, int d) {
  if (d == 3)
    return !(x.m[4] & y.m[3]);
  if (d == 4)
    return !(x.m[3] & y.m[4]);
  if (x.m[d] & (y.m[1] | y.m[2]))
    return false;
  return !(x.m[flip(d)] & y.m[flip(d)]);
}
bool tar(const R &x, const R &y, int d) {
  if (!labels(x, y, d))
    return false;
  if (d > 2)
    return d == y.b && (y.id == C || x.x[y.k] != flip(y.b));
  if (y.id == C) {
    if (x.x[2 - d] == 3)
      return false;
  } else if (x.x[y.k] == y.b)
    return false;
  return !(x.m[d] & ~y.m[flip(y.b)]);
}
// Necessary ordered label for generic rows, or a joint signed target.
bool act(const R &x, const R &y, int d) {
  int a = x.id, b = y.id;
  if (x.b != y.b) {
    if (mixed(a, b) != (d <= 2))
      return false;
  } else if (a == b || (a == C && b < 2) || (b == C && a < 2)) {
    if (d <= 2)
      return false;
  }
  if (int t = fixed(a, b))
    if (d != t)
      return false;
  return tar(x, y, d);
}
bool any(const R &x, const R &y) { return act(x, y, y.b) || act(x, y, 1) || act(x, y, 2); }
// Check all generic classes. Include the chosen centre with two forward marks.
bool active(const R &x, int span) {
  bool req = span == n;
  for (int i = 0; i < NC; i++) {
    if (i != C && i % n >= span)
      continue;
    bool have = false, plus = false, minus = false, cent = false;
    for (auto &y : F[i]) {
      if (!any(x, y) || !any(y, x))
        continue;
      have = true;
      if (y.id == C && y.x[0] == 3 && y.x[1] == 3)
        cent = true;
      if (act(x, y, 1) && act(y, x, 2))
        plus = true;
      if (act(x, y, 2) && act(y, x, 1))
        minus = true;
    }
    if (!have || (i == C && !cent))
      return false;
    if (i != C && x.id != C && mixed(i, x.id)) {
      if ((x.b == 3 || x.k >= 2) && (!plus || !minus))
        return false;
      if (x.b == 4 && x.k < 2 && (x.k == 0 ? !plus : !minus))
        return false;
    }
  }
  // Same-end targets include both signs for the full table. A restriction
  // still requires each class forced by a mark.
  int a = x.b;
  const R *used[n + 3];
  int sign[n + 3];
  auto rec = [&](auto &rec, int m, int pos) -> bool {
    if (m >= n + 3)
      throw runtime_error("targets");
    while (pos < span) {
      if (x.x[pos] == flip(a)) {
        bool hv = false;
        for (int j = 0; j < m; j++)
          if (used[j]->k == pos)
            hv = true;
        if (!hv)
          break;
      }
      pos++;
    }
    bool need = req && m < 2;
    if (!need && pos == span)
      return true;
    for (int i = 0; i < NC; i++) {
      if (i == C && a == 4)
        continue;
      if (i != C && (i / n + 3 != a || i % n >= span))
        continue;
      if (!need && i != pos + (a - 3) * n)
        continue;
      for (auto &y : F[i])
        for (int d = 1; d <= 2; d++) {
          if (need && d != m + 1)
            continue;
          if (!act(x, y, d) || !any(y, x))
            continue;
          bool ok = true;
          for (int j = 0; j < m; j++) {
            const R &z = *used[j];
            if (!act(z, y, a) && !(sign[j] != d && act(z, y, sign[j])))
              ok = false;
            if (!act(y, z, a) && !(sign[j] != d && act(y, z, d)))
              ok = false;
          }
          if (!ok)
            continue;
          used[m] = &y;
          sign[m] = d;
          if (rec(rec, m + 1, need ? 0 : pos + 1))
            return true;
        }
    }
    return false;
  };
  return rec(rec, 0, 0);
}
// A representative edge has no common red mark.
bool choose(int k) {
  for (auto &x : F[k])
    for (auto &y : F[k + n])
      if (!((x.m[1] | x.m[2]) & (y.m[1] | y.m[2])))
        return true;
  return false;
}
bool trim(int span) {
  for (int i = 0; i < NC; i++) {
    F[i].clear();
    if (i != C && i % n >= span)
      continue;
    W x{};
    find(i, x, 0, span);
    if (F[i].empty())
      return false;
  }
  for (int i = 0; i < span; i++)
    if (!choose(i))
      return false;
  for (;;) {
    bool changed = false;
    for (int i = 0; i < NC; i++) {
      if (i != C && i % n >= span)
        continue;
      for (int j = 0; j < (int)F[i].size();)
        if (!active(F[i][j], span)) {
          F[i][j] = F[i].back();
          F[i].pop_back();
          changed = true;
        } else
          ++j;
      if (F[i].empty())
        return false;
    }
    if (!changed)
      break;
  }
  for (int i = 0; i < span; i++)
    if (!choose(i))
      return false;
  return true;
}

// q lists high positive, high negative, low positive, low negative.
struct Prof {
  R r;
  array<int, 4> q;
  int hits[3]{};
  Prof(R z, array<int, 4> a) : r(z), q(a) {
    for (int h = 0; h < 4; h++) {
      hits[1 + h % 2] |= 1 << q[h];
      int off = h / 2 * n, mask = z.m[4 - h / 2] << off;
      if (mask >> q[h] & 1)
        mask &= (1 << q[h]) - 1;
      hits[2 - h % 2] |= mask;
    }
  }
  int marked() const { return r.m[4] | r.m[3] << n; }
  // Check an additional hit against recorded hits and marks.
  bool add(int c, int d) const {
    if (c == C)
      return !((hits[1] | hits[2] | marked()) >> (n + 2 - d) & 1) && !(hits[d] >> (n + d - 1) & 1);
    if ((hits[1] | hits[2] | marked()) >> (c < n ? c + n : c - n) & 1)
      return false;
    if (c >= n && c < n + 2) {
      if ((hits[1] | hits[2]) >> C & 1) {
        if (d != 2 - (c - n) || hits[d] >> C & 1)
          return false;
      }
      int j = c == n ? n + 1 : n;
      if (((hits[1] | hits[2] | marked()) >> j & 1) && (d != 1 + (c - n) || hits[d] >> j & 1))
        return false;
    }
    return true;
  }
  bool consistent() const {
    for (int d = 1; d <= 2; d++)
      for (int c = 0; c <= C; c++)
        if (hits[d] >> c & 1 && !add(c, d))
          return false;
    return true;
  }
};
bool comparison(const Prof &x, const Prof &y, int d) {
  if (!labels(x.r, y.r, d))
    return false;
  if (d > 2)
    return true;
  return !(x.hits[d] & y.marked()) && !(y.hits[flip(d)] & x.marked());
}
// Respect the chosen class priorities when testing ordered comparisons.
bool reaches(const Prof &x, const Prof &y, int d) {
  if (x.r.id < NC ? !act(x.r, y.r, d) : !tar(x.r, y.r, d))
    return false;
  if (!comparison(x, y, d))
    return false;
  if (d > 2)
    return true;
  if (!x.add(y.r.id, d))
    return false;
  int h = 2 * (y.r.b - 3) + d - 1, c = x.q[h], j = y.r.id;
  bool mandatory = x.marked() >> c & 1, early = x.marked() >> j & 1;
  if (early != mandatory)
    return mandatory;
  return c <= j;
}
vector<Prof> G[NC];
bool viable(const Prof &x) {
  for (int k : {0, 2}) {
    int i = x.q[k], j = x.q[k + 1], b = 3 + k / 2;
    bool ok = false;
    for (auto &y : G[i]) {
      if (!reaches(x, y, 1))
        continue;
      for (auto &z : G[j]) {
        if (!reaches(x, z, 2))
          continue;
        if ((reaches(y, z, b) || reaches(y, z, 1)) && (reaches(z, y, b) || reaches(z, y, 2))) {
          ok = true;
          break;
        }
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
  for (auto &group : G) {
    bool ok = false;
    for (auto &y : group) {
      if (!reaches(x, y, y.r.b) && !reaches(x, y, 1) && !reaches(x, y, 2))
        continue;
      if (x.r.id < NC && !reaches(y, x, x.r.b) && !reaches(y, x, 1) && !reaches(y, x, 2))
        continue;
      ok = true;
      break;
    }
    if (!ok)
      return false;
  }
  return viable(x);
}
// Generate selections for a fixed mark row.
template <class Fnc> bool generate_row(const R &x, Fnc accept) {
  int s[4]{};
  for (int k = 0; k < NC; k++) {
    int o = (k < n || k == C) ? 0 : 2;
    for (int d : {1, 2})
      for (auto &y : F[k])
        if (x.id < NC ? act(x, y, d) : tar(x, y, d)) {
          s[o + d - 1] |= 1 << k;
          break;
        }
  }
  auto prior = [&](int i, int j, int h) {
    int need = x.m[4 - h / 2] << (n * h / 2);
    return !need || ((need & -need) & ((1 << i) | (1 << j)));
  };
  for (int a = s[0]; a; a &= a - 1)
    for (int b = s[1]; b; b &= b - 1) {
      int u = __builtin_ctz(a), v = __builtin_ctz(b);
      if (!prior(u, v, 0))
        continue;
      int mask = ~(((1 << u) | (1 << v)) << n);
      for (int c = s[2] & mask; c; c &= c - 1)
        for (int d = s[3] & mask; d; d &= d - 1) {
          int w = __builtin_ctz(c), z = __builtin_ctz(d);
          if (!prior(w, z, 2))
            continue;
          Prof p(x, {u, v, w, z});
          if (!p.consistent())
            continue;
          if (accept(p))
            return true;
        }
    }
  return false;
}
bool assigned() {
  for (int i = 0; i < NC; i++) {
    G[i].clear();
    for (auto &x : F[i])
      generate_row(x, [i](const Prof &p) {
        G[i].push_back(p);
        return false;
      });
  }
  for (;;) {
    bool change = false;
    for (auto &h : G) {
      for (int j = 0; j < (int)h.size();) {
        if (valid(h[j]))
          j++;
        else
          h[j] = h.back(), h.pop_back(), change = true;
      }
      if (h.empty())
        return false;
    }
    if (!change)
      return true;
  }
}
template <class Accept> bool ordinary(R r, Accept accept) {
  return generate_row(r, [&](const Prof &p) { return valid(p) && accept(p); });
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
      if (ordinary(R(x, NC + 1),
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
    ordinary(R(x, NC + 1), [&](const Prof &y) {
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
long counts[7] = {};
#define each(i, b) for (int i = (b)._Find_first(); i < M; i = (b)._Find_next(i))
template <int M> struct Arc {
  using B = bitset<M>;
  // Ordinary comparisons, ordered comparisons, active profiles, end classes and
  // middle options.
  B edge[M][5], T[M][5], S, E[NC], mid[n];
  bool incompatible(int i, int j) { return !T[i][1][j] && !T[i][2][j] && !T[i][P[j].r.b][j]; }
  int cls(int i) { return P[i].r.id; }
  bool viable(int i, const B &must) {
    auto &f = P[i];
    for (int k = 0; k < n; k++)
      if ((edge[i][f.r.x[k]] & mid[k] & S).none())
        return false;
    for (int k = 0; k < NC; k++)
      if (((T[i][1] | T[i][2] | T[i][(k == C ? 3 : 3 + k / n)]) & E[k]).none())
        return false;
    each(j, must) if (incompatible(i, j)) return false;
    for (int b = 0; b < 2; b++) {
      int u = f.q[2 * b], v = f.q[2 * b + 1];
      auto A = E[u] & T[i][1], D = E[v] & T[i][2];
      bool pair = false;
      each(j, A) {
        each(k, D) if ((T[j][3 + b][k] || T[j][1][k]) && (T[k][3 + b][j] || T[k][2][j])) {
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
            each(j, h) if (!incompatible(i, j) && !incompatible(j, i)) {
              yes = true;
              break;
            }
            if (!yes) {
              ok = false;
              break;
            }
          }
          each(j, must) if (incompatible(i, j) || incompatible(j, i)) {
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
        each(i, S) for (int d : {1, 2, 3, 4}) each(k, T[i][d]) inverse[k][d].set(i);
        each(i, S) {
          for (int d : {1, 2}) {
            B allowed = edge[i][d];
            for (int h = 0; h < 4; h++) {
              int a = 3 + h / 2, r = 1 + h % 2;
              auto m = T[i][r] & E[P[i].q[h]];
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
  counts[5]++;
  if (!a->trim(true))
    return false;
  counts[6]++;
  return true;
}
void process() {
  counts[0]++;

  if (!assigned())
    return;
  counts[1]++;
  if (!mids())
    return;
  counts[2]++;
  generate();
  counts[3] += N;
  counts[4] = max(counts[4], (long)N);
  if (unresolved<128>()) {
    for (auto &r : mat)
      for (auto d : r)
        cout << d << ' ';
    cout << endl;
  }
}
// Keep the least prefix under simultaneous red reversal and path
// reflection and arbitrary permutations of the isolated components.
bool canon(int span) {
  W p{};
  for (int i = 0; i < n; i++)
    p[i] = i;
  for (int r = 0; r < 2; r++) {
    do {
      int c = 0;
      for (int j = 1; j < span && !c; j++)
        for (int i = 0; i < j && !c; i++)
          for (int k : {0, 1}) {
            int a = k ? j : i, b = k ? i : j;
            int d = mat[p[a]][p[b]];
            if (r && d < 3)
              d = flip(d);
            c = d - mat[a][b];
            if (c)
              break;
          }
      if (c < 0)
        return false;
    } while (next_permutation(p.begin() + 2, p.begin() + span));
    swap(p[0], p[1]);
  }
  return true;
}
bool triangle(int i, int j) {
  for (int k = 0; k < i; k++) {
    if (!legal(mat[i][j], mat[j][k], mat[i][k]) || !legal(mat[i][k], mat[k][j], mat[i][j]) ||
        !legal(mat[j][i], mat[i][k], mat[j][k]) || !legal(mat[j][k], mat[k][i], mat[j][i]) ||
        !legal(mat[k][i], mat[i][j], mat[k][j]) || !legal(mat[k][j], mat[j][i], mat[k][i]))
      return false;
  }
  return true;
}

// Keys include all ordered off-diagonal entries of a successful restriction.
using Key = unsigned long long;
unordered_set<Key> valid_sets[n + 1];
Key key(W &p, int len, int rev) {
  Key k = 1;
  for (int i = 0; i < len; i++)
    for (int j = 0; j < len; j++)
      if (i != j) {
        int d = mat[p[i]][p[j]];
        if (rev && d < 3)
          d = flip(d);
        k = 4 * k + d - 1;
      }
  return k;
}
vector<array<W, n>> keep[n + 1];
void save(int len) {
  W p{};
  array<W, n> m{};
  for (int i = 0; i < len; i++) {
    p[i] = i;
    copy(mat[i], mat[i] + len, m[i].begin());
  }
  keep[len].push_back(m);
  for (int r = 0; r < 2; r++) {
    do {
      valid_sets[len].insert(key(p, len, r));
    } while (next_permutation(p.begin() + 2, p.begin() + len));
    swap(p[0], p[1]);
  }
}
bool known(int len) {
  for (int i = 2; i < len - 1; i++) {
    W p{};
    for (int j = 0; j < len - 1; j++)
      p[j] = i == j ? len - 1 : j;
    if (!valid_sets[len - 1].count(key(p, len - 1, 0)))
      return false;
  }
  return true;
}

void go(int i, int j) {
  if (i < 0 || i > j || j >= n)
    throw runtime_error("Invalid prefix");
  if (i == j) {
    if (!known(j + 1) || !canon(j + 1))
      return;

    if (!trim(j + 1))
      return;
    if (j + 1 == n)
      process();
    else
      save(j + 1);
    return;
  }
  for (int d : {1, 2, 3, 4})
    for (int e : {1, 2, 3, 4}) {
      if (j == 1 && (d > 2 || e > 2))
        continue;
      if (d == e && d >= 3)
        continue;
      mat[i][j] = d;
      mat[j][i] = e;
      if (triangle(i, j))
        go(i + 1, j);
    }
}
int main() {
  go(0, 1);
  for (int t = 2; t < n; ++t) {
    cout << t << " " << keep[t].size() << " " << valid_sets[t].size() << endl;
    for (const auto &m : keep[t]) {
      for (int i = 0; i < t; i++)
        copy(m[i].begin(), m[i].begin() + t, mat[i]);
      go(0, t);
    }
  }
  for (long value : counts)
    cout << value << " ";
  cout << endl;
  if (counts[6])
    throw runtime_error("Surviving matrices");
}
