// Exclude four parallel components covering the four signed targets.
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <memory>
#include <stdexcept>

using namespace std;
constexpr int n = 4, M = 1536;
using B = bitset<M>;
using W = array<int, n>;
W w[n];
struct P {
  W x;
  int m;
  int k, a;
  W q;
};
P p[M];
int N;
B S, E[8], mid[4];
B edge[M][5], T[M][5], gen;
constexpr int labels[] = {1, 2, 3, 4};
int flip(int d) { return d <= 2 ? 3 - d : 7 - d; }
bool legal(int a, int b, int c) {
  if ((a <= 2) == (b <= 2) && (a <= 2) == (c <= 2))
    return a <= 2 ? a == b && a != c : a != b || a == c;
  return true;
}
bool permit(int i, int j, int d) {
  auto &a = p[i], &b = p[j];
  if (d <= 2) {
    W X = a.q, Y = b.q;
    for (int k = 0; k < 4; k++) {
      if (b.x[X[k]] == 4 - k / 2 && k % 2 + 1 != flip(d))
        return false;
      if (a.x[Y[k]] == 4 - k / 2 && k % 2 + 1 != d)
        return false;
    }
  }
  for (int k = 0; k < n; k++) {
    if (d <= 2 && (a.m == k || b.m == k) && a.x[k] == b.x[k])
      return false;
    if (!legal(d, b.x[k], a.x[k]))
      return false;
  }
  return true;
}
bool target(int i, int j, int d) {
  auto &a = p[i], &b = p[j];
  if (!edge[i][d].test(j))
    return false;
  if (d <= 2) {
    if (a.x[b.m] == d || a.x[b.m] == b.a)
      return false;
    W Q = a.q;
    for (int k = 0; k < 4; k++)
      if (Q[k] == b.m && (3 + k / 2 != b.a))
        return false;
    for (int k = 0; k < n; k++)
      if (a.x[k] == d && b.x[k] != flip(b.a))
        return false;
  } else if (a.x[b.m] == flip(b.a) || d != b.a)
    return false;
  return true;
}
#define each(i, b) for (int i = (b)._Find_first(); i < M; i = (b)._Find_next(i))

bool fits(W x) {
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++)
      if (i != j && !legal(x[i], w[i][j], x[j]))
        return false;
  return true;
}

// Test each chosen high and low pair of rows before building the profiles.
bool possible_pair(int k) {
  for (int q = 0; q < 125; q++) {
    W h, l;
    int m = q;
    for (int i = 0; i < n; i++) {
      if (i == k) {
        h[i] = 3;
        l[i] = 4;
        continue;
      }
      int choice = m % 5;
      m /= 5;
      h[i] = (choice == 1 || choice == 2) ? choice : 4;
      l[i] = (choice == 3 || choice == 4) ? choice - 2 : 3;
    }
    if (fits(h) && fits(l))
      return true;
  }
  return false;
}

void insert_profile(W x, W q, int m) {
  if (N >= M)
    throw runtime_error("profile bound exceeded");
  int a = m < 0 ? 0 : x[m], k = m < 0 ? -1 : (a - 3) * n + m;
  p[N] = {x, m, k, a, q};
  if (m >= 0 && count(x.begin(), x.end(), a) == 1) {
    E[k].set(N);
    gen.set(N);
  }
  for (int i = 0; i < n; i++) {
    bool match = x[i] > 2;
    for (int j = 0; j < n; j++)
      if (i != j && x[j] != w[i][j])
        match = false;
    if (match)
      mid[i].set(N);
  }
  N++;
}
void init() {
  N = 0;
  gen.reset();
  for (auto &e : E)
    e.reset();
  for (auto &m : mid)
    m.reset();
  for (int g = 0; g < 256; g++) {
    W x;
    for (int k = 0; k < n; k++)
      x[k] = 1 + ((g >> (2 * k)) & 3);
    if (!fits(x))
      continue;
    // q[0],q[1],q[2],q[3] are target indices in order high+, high-, low+, low-.
    for (int z = 0; z < 256; z++) {
      W q;
      bool valid = true;
      for (int k = 0; k < 4; k++) {
        q[k] = (z >> (2 * k)) & 3;
        if (x[q[k]] == 3 + k / 2 || x[q[k]] == 1 + k % 2)
          valid = false;
      }
      if (!valid || q[0] == q[2] || q[0] == q[3] || q[1] == q[2] ||
          q[1] == q[3])
        continue;
      if (q[0] == q[1])
        insert_profile(x, q, q[0]);
      if (q[2] == q[3])
        insert_profile(x, q, q[2]);
      if (q[0] != q[1] && q[2] != q[3])
        insert_profile(x, q, -1);
    }
  }
  S.reset();
  for (int i = 0; i < N; i++)
    S.set(i);
  for (int i = 0; i < N; i++)
    for (int d : labels) {
      T[i][d].reset();
      edge[i][d].reset();
      for (int j = 0; j < N; j++)
        if (permit(i, j, d))
          edge[i][d].set(j);
      each(j, gen) if (target(i, j, d)) T[i][d].set(j);
    }
}
bool flag(int i, int j) {
  int a = p[i].a, b = p[j].a;
  if (a != b && p[i].m == p[j].m)
    return edge[i][1][j] && edge[i][2][j];
  if (a == b && p[i].m != p[j].m)
    return true;
  return edge[i][b][j];
}
bool incompatible(int i, int j) {
  return !T[i][1][j] && !T[i][2][j] && !T[i][p[j].a][j];
}
bool viable(int i, B must) {
  auto &f = p[i];
  for (int k = 0; k < n; k++)
    if ((edge[i][f.x[k]] & mid[k] & S).none())
      return false;
  for (int k = 0; k < 8; k++)
    if (((T[i][1] | T[i][2] | T[i][3 + k / 4]) & E[k]).none())
      return false;
  each(j, must) if (incompatible(i, j)) return false;
  const auto &q = f.q;
  bool ok = true;
  for (int h = 0; h < 4; h++) {
    int a = 3 + h / 2, d = 1 + h % 2;
    int k = q[h] + 4 * (a - 3);
    if ((T[i][d] & E[k]).none())
      ok = false;
  }
  for (int b = 0; b < 2 && ok; b++) {
    bool pair = false;
    int u = q[2 * b] + 4 * b, v = q[2 * b + 1] + 4 * b;
    if (u == v)
      continue;
    each(j, E[u]) if (T[i][1][j]) each(k, E[v]) if (T[i][2][k]) {
      if ((T[j][3 + b][k] || T[j][1][k]) && (T[k][3 + b][j] || T[k][2][j]))
        pair = true;
    }
    if (!pair)
      ok = false;
  }
  return ok;
}
long calls = 0;
int prune(bool saturation, const B &fixedG) {
  for (;;) {
    bool ch = false;
    B must = fixedG;
    for (auto &e : E) {
      e &= S;
      if (e.none())
        return 0;
      if (e.count() == 1)
        must |= e;
    }
    for (int k = 0; k < n; k++)
      if ((S & mid[k]).none())
        return 0;
    each(i, must) if (!E[p[i].k][i]) return 0;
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
    each(i, S) if (!viable(i, must)) S.reset(i), ch = true;
    if (S.none())
      return 0;
    each(i, S) for (int d : labels) edge[i][d] &= S;
    if (!ch && saturation)
      each(i, S) for (int d : {1, 3}) each(j, edge[i][d]) {
        bool ok = true;
        for (int a : labels)
          for (int b : labels)
            if (legal(d, b, a) && (edge[i][a] & edge[j][b]).none()) {
              ok = false;
              break;
            }
        if (!ok)
          edge[i][d].reset(j), edge[j][flip(d)].reset(i), ch = true;
      }
    if (!ch)
      return S.count();
    each(i, S) for (int d : labels) T[i][d] &= edge[i][d];
  }
}

struct Backup {
  B saveS, saveE[8], saveM[4], D[M][5];
  void save() {
    saveS = S;
    for (int k = 0; k < 8; k++)
      saveE[k] = E[k];
    for (int k = 0; k < 4; k++)
      saveM[k] = mid[k];
    each(i, S) for (int d : labels) D[i][d] = edge[i][d];
  }
  void restore() {
    S = saveS;
    for (int k = 0; k < 8; k++)
      E[k] = saveE[k];
    for (int k = 0; k < 4; k++)
      mid[k] = saveM[k];
    each(i, S) for (int d : labels) edge[i][d] = D[i][d];
    each(i, S) for (int d : labels) {
      T[i][d].reset();
      each(j, gen) if (target(i, j, d)) T[i][d].set(j);
    }
  }
};
bool branch(B fixedG) {
  calls++;
  if (!prune(true, fixedG))
    return false;
  int best = -1, score = 0;
  B pool;
  for (auto &g : E)
    pool |= g;
  each(i, pool) {
    if (fixedG[i])
      continue;
    int s = 0;
    each(j, S) if (incompatible(j, i)) s++;
    each(j, pool) if (!flag(i, j) || !flag(j, i) || incompatible(i, j)) s++;
    if (s > score)
      score = s, best = i;
  }
  int m = -1;
  if (best < 0) {
    for (int k = 0; k < n; k++)
      each(i, mid[k]) if (S[i]) {
        int s = 0;
        each(j, S) if (!edge[j][p[j].x[k]][i]) s++;
        if (s > score)
          score = s, best = i, m = k;
      }
  }
  if (best < 0)
    return true;
  auto b = make_unique<Backup>();
  b->save();
  if (m >= 0)
    mid[m].reset(), mid[m].set(best);
  else
    fixedG.set(best);
  if (branch(fixedG)) {
    return true;
  }
  b->restore();
  b.reset();
  if (m >= 0)
    mid[m].reset(best);
  else
    fixedG.reset(best), E[p[best].k].reset(best);
  return branch(fixedG);
}

bool canonical() {
  W perm{0, 1, 2, 3};
  do {
    for (int red : {0, 1})
      for (int blue : {0, 1}) {
        int cmp = 0;
        for (int i = 0; i < n && !cmp; i++)
          for (int j = 0; j < n && !cmp; j++)
            if (i != j) {
              int v = w[perm[i]][perm[j]];
              if (v <= 2 ? red : blue)
                v = flip(v);
              cmp = v - w[i][j];
            }
        if (cmp < 0)
          return false;
      }
  } while (next_permutation(perm.begin(), perm.end()));
  return true;
}
int raw = 0, canonical_count = 0, pairs = 0, initial = 0;
void enumerate(int r) {
  if (r == 6) {
    raw++;
    if (!canonical())
      return;
    canonical_count++;
    for (int k = 0; k < n; k++)
      if (!possible_pair(k))
        return;
    pairs++;
    init();
    if (prune(false, B{})) {
      initial++;
      if (branch(B{}))
        throw runtime_error("unresolved case");
    }
    return;
  }
  constexpr int from[] = {0, 0, 1, 0, 1, 2}, to[] = {1, 2, 2, 3, 3, 3};
  int i = from[r], j = to[r];
  for (int a : labels)
    for (int b : labels) {
      if (a == b && a >= 3)
        continue;
      w[i][j] = a;
      w[j][i] = b;
      bool ok = true;
      for (int k = 0; k < i; k++) {
        array<int, 3> ord{k, i, j};
        do {
          if (!legal(w[ord[0]][ord[1]], w[ord[1]][ord[2]], w[ord[0]][ord[2]]))
            ok = false;
        } while (next_permutation(ord.begin(), ord.end()));
      }
      if (ok)
        enumerate(r + 1);
    }
}
int main() {
  enumerate(0);
  cout << raw << " " << canonical_count << " " << pairs << " " << initial << " "
       << calls << "\n";
}
