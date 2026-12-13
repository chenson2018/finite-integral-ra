// GNU C++17 with libstdc++ bitset index iteration. Leave assertions enabled.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <vector>

using namespace std;
constexpr int m = 7;
constexpr int capacity = 1600;
using Mask = bitset<capacity>;
using Profile = array<int, m>;
using Edges = array<Mask, 3>;
using Domains = array<vector<int>, m>;

// 0 means a nonedge on distinct vertices, 1 an arc, 2 a reversed arc.
int inverse(int a) { return a == 0 ? 0 : 3 - a; }
bool triangle(int c, int b, int a) {
    return c == 0 || b == 0 || a == 0 || (c == b && a != c);
}

vector<Profile> P;
vector<Edges> edges;
Domains initial;
array<int, m> chosen;
array<int, m+1> counts{};
int saturated = 0, projected = 0, survivors = 0;

bool valid(int x, int y, int c) {
    for (int k = 0; k < m; ++k)
        if (!triangle(c, P[y][k], P[x][k])) return false;
    return true;
}

void initialize() {
    for (int i = 0; i < 2187; ++i) {
        int digits = i;
        Profile p;
        for (int j = m-1; j >= 0; --j) {
            p[j] = digits % 3;
            digits /= 3;
        }
        int hits = m - count(p.begin(), p.end(), 0);
        if (hits < 3 || hits > 5) continue;
        if (hits <= 4)
            for (int j = 0; j < m; ++j)
                if (!p[j]) initial[j].push_back(P.size());
        P.push_back(p);
    }
    assert(P.size() == 1512 && P.size() < capacity);
    edges.resize(P.size());
    for (int x = 0; x < int(P.size()); ++x)
        for (int y = 0; y < int(P.size()); ++y)
            for (int c = 0; c <= 2; ++c)
                if (valid(x, y, c)) edges[x][c].set(y);
}

// During enumeration check the required edges to the chosen generic rows.
// A missing arc must be replaced by a directed two-step path.
bool partial(int d, Mask &live) {
    for (int x = live._Find_first(); x < capacity; x = live._Find_next(x))
        if (!edges[x][P[x][d]][chosen[d]]) live.reset(x);
    bool changed;
    do {
        changed = false;
        for (int x = live._Find_first(); x < capacity; x = live._Find_next(x)) {
            bool ok = true;
            for (int k = 0; k <= d && ok; ++k) {
                int y = chosen[k], c = P[x][k];
                if (c != 1 && (edges[x][1] & edges[y][2] & live).none()) ok = false;
                if (c != 2 && (edges[x][2] & edges[y][1] & live).none()) ok = false;
            }
            if (!ok) {
                live.reset(x);
                changed = true;
            }
        }
        for (int k = 0; k <= d; ++k)
            if (!live[chosen[k]]) return false;
    } while (changed);
    return true;
}

// Local indices are used both for the ordinary profiles and for their
// decorations by a label from a single fixed ordinary point.
struct Table {
    vector<int> profile;
    vector<Edges> out;
    array<int, m> generic;
    Mask live;

    Table() { generic.fill(-1); }

    int add(int p) {
        int i = profile.size();
        assert(i < capacity);
        profile.push_back(p);
        out.emplace_back();
        live.set(i);
        return i;
    }

    bool close(bool anchored) {
        for (int g : generic) if (g < 0) return false;
        bool changed;
        do {
            changed = false;
            for (int x = live._Find_first(); x < capacity; x = live._Find_next(x)) {
                for (int y = live._Find_first(); y < capacity; y = live._Find_next(y)) {
                    for (int c : {0, 1}) if (out[x][c][y]) {
                        // For c = 1 we need the path from y back to x.
                        // A nonedge requires both paths.
                        bool ok = (out[x][2] & out[y][1] & live).any();
                        if (!c && (out[x][1] & out[y][2] & live).none()) ok = false;
                        if (!ok) {
                            out[x][c].reset(y);
                            out[y][inverse(c)].reset(x);
                            changed = true;
                        }
                    }
                }
                bool keep = true;
                for (int k = 0; k < m; ++k)
                    if (!out[x][P[profile[x]][k]][generic[k]]) keep = false;
                if (anchored && x && !out[x][0][0] && !out[x][1][0] &&
                    !out[x][2][0]) keep = false;
                if (!keep) {
                    live.reset(x);
                    changed = true;
                }
            }
            if (anchored && !live[0]) return false;
            for (int g : generic) if (!live[g]) return false;
        } while (changed);
        return true;
    }

    bool anchor(int u) {
        Table t;
        vector<int> original{u}, mark{-1};
        t.add(profile[u]);
        for (int x = live._Find_first(); x < capacity; x = live._Find_next(x)) {
            for (int a = 0; a < 3; ++a) if (out[u][a][x]) {
                int j = t.add(profile[x]);
                original.push_back(x);
                mark.push_back(a);
                for (int k = 0; k < m; ++k)
                    if (generic[k] == x && P[profile[u]][k] == a) t.generic[k] = j;
            }
        }
        for (int i = 1; i < int(original.size()); ++i) {
            t.out[0][mark[i]].set(i);
            t.out[i][inverse(mark[i])].set(0);
            for (int j = 1; j < int(original.size()); ++j)
                for (int c = 0; c < 3; ++c)
                    if (out[original[i]][c][original[j]] && triangle(mark[i], c, mark[j]))
                        t.out[i][c].set(j);
        }
        if (!t.close(true)) return false;
        // For each realized pair at u, the second endpoint survives
        // with its actual label from the chosen first endpoint.
        Edges residual{};
        for (int i = t.live._Find_first(); i < capacity; i = t.live._Find_next(i))
            if (i) residual[mark[i]].set(original[i]);
        for (int c = 0; c < 3; ++c) {
            for (int y = live._Find_first(); y < capacity; y = live._Find_next(y)) {
                if (!residual[c][y]) {
                    out[u][c].reset(y);
                    out[y][inverse(c)].reset(u);
                }
            }
        }
        return true;
    }
};

void test(const Mask &live) {
    Table t;
    for (int x = live._Find_first(); x < capacity; x = live._Find_next(x)) {
        int i = t.add(x);
        for (int k = 0; k < m; ++k)
            if (x == chosen[k]) t.generic[k] = i;
    }
    for (int i = 0; i < int(t.profile.size()); ++i)
        for (int j = 0; j < int(t.profile.size()); ++j)
            for (int c = 0; c < 3; ++c)
                if (edges[t.profile[i]][c][t.profile[j]]) t.out[i][c].set(j);
    if (!t.close(false)) return;
    ++saturated;
    for (int i : t.generic) if (!t.anchor(i)) return;
    ++projected;
    for (int x = t.live._Find_first(); x < capacity; x = t.live._Find_next(x))
        if (!t.anchor(x)) t.live.reset(x);
    if (!t.close(false)) return;
    ++survivors;
}

// Permute unchosen indices within each class of identical earlier columns.
bool ordered(int d, int candidate) {
    for (int j = d+1; j < m; ++j)
        for (int i = d+1; i < j; ++i) {
            bool same = true;
            for (int k = 0; k < d; ++k)
                if (P[chosen[k]][i] != P[chosen[k]][j]) same = false;
            if (same && P[candidate][i] > P[candidate][j]) return false;
        }
    return true;
}

void search(int d, const Domains &domains, const Mask &live) {
    ++counts[d];
    if (d == m) {
        test(live);
        return;
    }
    for (int x : domains[d]) if (live[x] && ordered(d, x)) {
        chosen[d] = x;
        Domains next;
        bool ok = true;
        for (int k = d+1; k < m && ok; ++k) {
            for (int y : domains[k])
                if (live[y] && edges[x][P[x][k]][y] && edges[y][P[y][d]][x])
                    next[k].push_back(y);
            if (next[k].empty()) ok = false;
        }
        Mask reduced = live;
        if (ok && partial(d, reduced)) search(d+1, next, reduced);
    }
}

int main() {
    initialize();
    Mask all;
    for (int x = 0; x < int(P.size()); ++x) all.set(x);
    search(0, initial, all);
    for (int n : counts) cout << n << ' ';
    cout << '\n' << saturated << ' ' << projected << ' ' << survivors << endl;
    assert(counts[m] == 177072 && saturated == 3807 && projected == 66 && survivors == 0);
}
