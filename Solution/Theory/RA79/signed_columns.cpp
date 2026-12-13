// Released under Apache 2.0 license as described in the file LICENSE.
//
// Standalone verifier for the one-sided five-column obstruction.
// Build with g++ -std=c++17 -O3 -march=native signed_columns.cpp -o signed_columns
// GNU libstdc++ is used for bitset iteration. Do not disable assert.
// Run ./signed_columns, or partition into ./signed_columns <residue> <modulus> .
#include <bits/stdc++.h>
using namespace std;
using P = array<int, 7>;
using L = vector<P>;
using B = bitset<192>;
bool T(int c, int b, int a) {
    if (max({a, b, c}) <= 2) return c == b && a != c;
    if (min({a, b, c}) >= 3) return c != b || c == a;
    return true;
}
bool edge(P x, P y, int c, int m) {
    for (int k = 0; k < m; k++)
        if (!T(c, y[k], x[k])) return false;
    return true;
}
int hits(P x) { return 5 - count(x.begin(), x.begin() + 5, 3); }
vector<pair<int, int>> need[5];
// A prefix of five high labels, or six labels including the low.
// The unique blue value in each such position receives ternary digit 0.
int key(P x, int m) {
    int a = 0;
    for (int i = 0; i < m; i++) a = a * 3 + (x[i] == 4 ? 0 : x[i] % 3);
    return a;
}
int code[8][1024];
// Edges projected to prefixes are stored as masks with bit c for label c.
struct E {
    unsigned char a[80][80];
    bool add(E const &o) {
        bool ch = false;
        for (int i = 0; i < 80; i++)
            for (int j = 0; j < 80; j++) {
                if ((a[i][j] | o.a[i][j]) != a[i][j]) ch = true;
                a[i][j] |= o.a[i][j];
            }
        return ch;
    }
    bool meet(E const &o) {
        bool ch = false;
        for (int i = 0; i < 80; i++)
            for (int j = 0; j < 80; j++) {
                if ((a[i][j] & o.a[i][j]) != a[i][j]) ch = true;
                a[i][j] &= o.a[i][j];
            }
        return ch;
    }
};
E base[7], imageE;
unsigned char needL[35];
bool strong = false;
// Check possible edges incident with a point of profile x.
// In this refinement the additional coordinate is the label to that point.
// Index zero represents the point itself. Skipping an oversized check is safe.
bool anchorAC(int x, L const &G, L const &Y, int id[], B A[][5], B live, B R[][5]) {
    int n = Y.size();
    int p[192], a[192], r = 1, gen[7];
    p[0] = x;
    a[0] = 0;
    for (int i = 0; i < n; i++)
        if (live[i])
            for (int c = 1; c <= 4; c++)
                if (A[i][c][x]) {
                    if (r >= 192) return false;
                    p[r] = i;
                    a[r] = c;
                    r++;
                }
    auto rev = [](int v) { return v <= 2 ? 3 - v : 7 - v; };
    for (int k = 0; k < (int)G.size(); k++) {
        int j = 1;
        while (j < r && (p[j] != id[k] || a[j] != rev(Y[x][k]))) j++;
        if (j == r) return true;
        gen[k] = j;
    }
    B D[192][5], fresh;
    for (int i = 0; i < r; i++) {
        fresh.set(i);
        for (int j = 0; j < r; j++)
            for (int c = 1; c <= 4; c++)
                if (A[p[i]][c][p[j]]) {
                    if ((!i && !j) || (!i && rev(a[j]) != c) || (!j && a[i] != c) ||
                        (i && j && !T(c, a[j], a[i])))
                        continue;
                    D[i][c].set(j);
                }
    }
    bool ch = true;
    while (ch) {
        ch = false;
        for (int i = 0; i < r; i++)
            if (fresh[i]) {
                for (int k = 0; k < (int)G.size(); k++)
                    if (!D[i][Y[p[i]][k]][gen[k]]) {
                        fresh.reset(i);
                        ch = true;
                        break;
                    }
            }
        if (!fresh[0]) return true;
        for (int k = 0; k < (int)G.size(); k++)
            if (!fresh[gen[k]] || !D[gen[k]][3][gen[k]]) return true;
        for (int i = 0; i < r; i++)
            if (fresh[i])
                for (int c : {1, 3}) {
                    B can = D[i][c] & fresh;
                    for (int j = can._Find_first(); j < r; j = can._Find_next(j)) {
                        for (auto [b, e] : need[c])
                            if ((D[i][b] & D[j][e] & fresh).none()) {
                                D[i][c].reset(j);
                                D[j][c + 1].reset(i);
                                ch = true;
                                break;
                            }
                    }
                }
    }
    for (int i = 0; i < r; i++)
        if (fresh[i])
            for (int j = 0; j < r; j++)
                if (fresh[j])
                    for (int c = 1; c <= 4; c++)
                        if (D[i][c][j]) R[p[i]][c].set(p[j]);
    return true;
}
// Enforce all required edges to generic profiles, and every binary witness.
// If feasible, collect the surviving ordinary edges in imageE.
bool support(L G, L &Y, int m, int h = -1, int d = -1) {
    int n = Y.size();
    assert(n <= 192);
    int key5[192], key6[192];
    for (int i = 0; i < n; i++) {
        key5[i] = code[5][key(Y[i], 5)];
        if (m >= 6) key6[i] = code[6][key(Y[i], 6)];
    }
    int id[7];
    for (int k = 0; k < (int)G.size(); k++) {
        id[k] = find_if(Y.begin(), Y.end(),
                        [&](P y) { return equal(y.begin(), y.begin() + m, G[k].begin()); }) -
                Y.begin();
        if (id[k] == n) return false;
    }
    B A[192][5], live;
    for (int i = 0; i < n; i++) {
        live.set(i);
        for (int j = 0; j < n; j++)
            for (int c = 1; c <= 4; c++)
                if ((base[5].a[key5[i]][key5[j]] >> c & 1) &&
                    (m == 5 || base[6].a[key6[i]][key6[j]] >> c & 1) && edge(Y[i], Y[j], c, m))
                    A[i][c].set(j);
    }
    bool change = true;
    while (change) {
        change = false;
        for (int i = 0; i < n; i++)
            if (live[i]) {
                bool ok = true;
                for (int k = 0; k < (int)G.size(); k++)
                    if (!A[i][Y[i][k]][id[k]]) ok = false;
                for (int c = 1; c <= 4; c++)
                    if ((A[i][c] & live).none()) ok = false;
                if (!ok) {
                    live.reset(i);
                    change = true;
                }
            }
        for (int k = 0; k < (int)G.size(); k++)
            if (!live[id[k]] || !A[id[k]][3][id[k]]) return false;
        for (int i = 0; i < n; i++)
            if (live[i])
                for (int c : {1, 3}) {
                    B can = A[i][c] & live;
                    for (int j = can._Find_first(); j < n; j = can._Find_next(j)) {
                        for (auto [a, b] : need[c])
                            if ((A[i][a] & A[j][b] & live).none()) {
                                A[i][c].reset(j);
                                A[j][c + 1].reset(i);
                                change = true;
                                break;
                            }
                    }
                }
    }
    if (strong && m >= 7) {
        for (int x = 0; x < n; x++)
            if (live[x]) {
                B R[192][5];
                if (!anchorAC(x, G, Y, id, A, live, R)) continue;
                if (R[x][1].none()) {
                    live.reset(x);
                    continue;
                }
                for (int i = 0; i < n; i++)
                    for (int c = 1; c <= 4; c++) {
                        A[x][c][i] = R[x][c][i];
                        A[i][c][x] = R[i][c][x];
                    }
            }
        for (int k = 0; k < (int)G.size(); k++)
            if (!live[id[k]] || !A[id[k]][3][id[k]]) return false;
    }
    if (h >= 0 && !A[id[h]][d][id[5]]) return false;
    if (strong && h >= 0 && (!A[id[h]][3][id[6]] || !A[id[6]][3][id[5]])) return false;
    for (int i = 0; i < n; i++)
        if (live[i]) {
            if (m == 6) needL[key5[i]] |= 1 << Y[i][5];
            for (int c = 1; c <= 4; c++) {
                B can = A[i][c] & live;
                for (int j = can._Find_first(); j < n; j = can._Find_next(j))
                    imageE.a[m == 7 ? key6[i] : key5[i]][m == 7 ? key6[j] : key5[j]] |= 1 << c;
            }
        }
    L z;
    for (int i = 0; i < n; i++)
        if (live[i]) z.push_back(Y[i]);
    Y = z;
    return true;
}
// Allowed return labels on the simultaneous contact of sign d from H_i to L.
int opt(P x, int i, int d) {
    if (x[i] != 3 && x[5] != 4 && (x[i] != d || x[5] != 3 - d)) return 0;
    return 6 + 8 * (x[5] != 4) + 16 * (x[i] != 3);
}
int testCount = 0;
// Choose the return labels at the five high and one low generic profiles.
// In the second pass also choose the full generic profile of the middle.
bool ret(L &G, L &Y, int i, int d, int k = 0) {
    if (k == 6) {
        L Z;
        for (P y : Y) {
            for (int e = opt(y, i, d); e; e &= e - 1) {
                y[6] = __builtin_ctz(e);
                bool ok = true;
                for (int j = 0; j < 6; j++)
                    if (!T(y[j], G[j][6], y[6])) ok = false;
                if (ok) Z.push_back(y);
            }
        }
        testCount++;
        if (!strong) return support(G, Z, 7, i, d);
        bool ans = false;
        for (P w : Z)
            if (hits(w) == 2 && w[6] >= 3) {
                bool ok = true;
                for (P g : G)
                    if (!edge(g, w, g[6], 7)) ok = false;
                if (!ok) continue;
                L R;
                for (P z : Z)
                    if (edge(z, w, z[6], 7)) R.push_back(z);
                G.push_back(w);
                if (support(G, R, 7, i, d)) ans = true;
                G.pop_back();
            }
        return ans;
    }
    bool ans = false;
    for (int e = opt(G[k], i, d); e; e &= e - 1) {
        G[k][6] = __builtin_ctz(e);
        bool ok = true;
        for (int j = 0; j < k; j++)
            if (!T(G[k][j], G[j][6], G[k][6]) || !T(G[j][k], G[k][6], G[j][6])) ok = false;
        if (ok && ret(G, Y, i, d, k + 1)) ans = true;
    }
    return ans;
}
// Enumerate one low probe at a time with arbitrary high profile and incoming labels.
// Its mandatory returns arise from either independent order of sampling.
// For each such return, union the surviving projections, then intersect the unions.

int solve(L &G, L &Y) {
    int good = 0;
    unsigned char allowedLow[35][35] = {}, matches[5][35] = {};
    auto idx = [](P x) { return code[5][key(x, 5)]; };
    E joins[5][3] = {};
    unsigned char lg[35] = {};
    for (P l : Y)
        if (hits(l) == 2) {
            l[5] = 4;
            G.push_back(l);
            for (int mask = 0; mask < 243; mask++) {
                int u = mask;
                for (int i = 0; i < 5; i++) {
                    int a = u % 3 + 1;
                    G[i][5] = a == 3 ? 4 : a;
                    u /= 3;
                }
                bool ok = true;
                for (int i = 0; i < 6; i++)
                    for (int j = 0; j < 6; j++)
                        if (!T(G[i][j], G[j][5], G[i][5])) ok = false;
                if (!ok) continue;
                L Z;
                for (P y : Y)
                    for (int a : {1, 2, 4}) {
                        y[5] = a;
                        bool ok = edge(y, l, a, 5);
                        for (int j = 0; j < 6; j++)
                            if (!T(y[j], G[j][5], a)) ok = false;
                        if (ok) Z.push_back(y);
                    }
                assert(Z.size() <= 80);
                for (int z = 0; z < (int)Z.size(); z++) code[6][key(Z[z], 6)] = z;
                memset(&base[6], 255, sizeof(E));
                bool pass[5][3] = {};
                bool changed = true;
                while (changed && ok) {
                    changed = false;
                    if (!support(G, Z, 6)) {
                        ok = false;
                        break;
                    }
                    for (int i = 0; i < 5 && ok; i++)
                        for (int d : {1, 2})
                            if ((G[i][5] == d || G[5][i] == 3 - d)) {
                                imageE = E{};
                                pass[i][d] = ret(G, Z, i, d);
                                if (!pass[i][d]) {
                                    ok = false;
                                    break;
                                }
                                changed |= base[6].meet(imageE);
                            }
                }
                if (!ok) continue;
                memset(needL, 0, sizeof needL);
                imageE = E{};
                if (!support(G, Z, 6)) continue;
                for (int j = 0; j < 35; j++) {
                    lg[j] |= needL[j];
                    allowedLow[j][idx(l)] |= needL[j];
                }
                E temp = base[6];
                for (int i = 0; i < 5; i++)
                    for (int d : {1, 2}) {
                        base[6] = temp;
                        if (!pass[i][d]) {
                            imageE = E{};
                            if (!ret(G, Z, i, d)) continue;
                            base[6].meet(imageE);
                        }
                        imageE = E{};
                        auto zz = Z;
                        if (!support(G, zz, 6)) continue;
                        joins[i][d].add(imageE);
                        good |= 1 << (2 * i + d - 1);
                        matches[i][idx(l)] |= 1 << d;
                    }
            }
            G.pop_back();
        }
    // A high generic point can use an arbitrarily low probe of either sign.
    // The low probe can vary with the point, but its five-label profile can be fixed.
    if (good == 1023)
        for (int i = 0; i < 5; i++)
            for (int d : {1, 2}) {
                bool possible = false;
                for (P l : Y)
                    if ((allowedLow[idx(G[i])][idx(l)] & matches[i][idx(l)]) >> d & 1)
                        possible = true;
                if (!possible) return -2;
            }
    // Project to five high coordinates, retaining every actual edge.
    bool changed = false;
    for (int i = 0; i < 5; i++)
        for (int d : {1, 2}) changed |= base[5].meet(joins[i][d]);
    for (P x : Y) {
        int v = code[5][key(x, 5)];
        if ((lg[v] & 6) != 6)
            for (int j = 0; j < 35; j++) {
                if (base[5].a[v][j]) changed = true;
                base[5].a[v][j] = base[5].a[j][v] = 0;
            }
    }
    if (good == 1023 && changed) {
        if (!support(G, Y, 5)) return -1;
        return solve(G, Y);
    }
    return good;
}

// Enumerate the five high generic profiles. For canonicalization only,
// use 0 for blue so red reversal is negation modulo 3.
using Matrix = array<array<int, 5>, 5>;
set<Matrix> canonical;
int raw = 0;
void diagonals(L &G) {
    int k = G.size();
    if (k < 5) {
        for (int u = 0; u < 5; u++)
            for (int v = 0; v < 5; v++)
                if (u != k && v != k && u != v) {
                    P row = {3, 3, 3, 3, 3, 0, 0};
                    row[u] = 1;
                    row[v] = 2;
                    G.push_back(row);
                    bool ok = true;
                    for (P x : G)
                        for (int j = 0; j <= k; j++)
                            if (!edge(x, G[j], x[j], 5)) ok = false;
                    if (ok) diagonals(G);
                    G.pop_back();
                }
        return;
    }
    raw++;
    Matrix first;
    array<int, 5> p = {0, 1, 2, 3, 4};
    for (int i = 0; i < 5; i++)
        for (int j = 0; j < 5; j++) first[i][j] = G[i][j] % 3;
    do {
        for (int d : {1, 2}) {
            Matrix a;
            for (int i = 0; i < 5; i++)
                for (int j = 0; j < 5; j++) a[i][j] = G[p[i]][p[j]] * d % 3;
            if (a < first) return;
        }
    } while (next_permutation(p.begin(), p.end()));
    canonical.insert(first);
}

int main(int argc, char **argv) {
    int residue = argc > 1 ? atoi(argv[1]) : 0;
    int modulus = argc > 2 ? atoi(argv[2]) : 1;
    assert(0 <= residue && residue < modulus);
    for (int c = 1; c <= 4; c++)
        for (int a = 1; a <= 4; a++)
            for (int b = 1; b <= 4; b++)
                if (T(c, b, a)) need[c].push_back({a, b});
    L G;
    diagonals(G);
    assert(raw == 26892 && canonical.size() == 131);
    int cur = -1, checked = 0, slow = 0;
    for (auto M : canonical) {
        cur++;
        if (cur % modulus != residue) continue;
        G.assign(5, P{});
        for (int i = 0; i < 5; i++)
            for (int j = 0; j < 5; j++) G[i][j] = M[i][j] ? M[i][j] : 3;
        L Y;
        for (int j = 0; j < 243; j++) {
            P x{};
            int r = j;
            for (int i = 0; i < 5; i++) {
                x[i] = r % 3 + 1;
                r /= 3;
            }
            if (find(x.begin(), x.end(), 1) == x.end() ||
                find(x.begin(), x.end(), 2) == x.end())
                continue;
            bool ok = true;
            for (int i = 0; i < 5; i++)
                if (!edge(x, G[i], x[i], 5)) ok = false;
            if (ok) Y.push_back(x);
        }
        assert(Y.size() <= 35);
        for (int z = 0; z < (int)Y.size(); z++) code[5][key(Y[z], 5)] = z;
        memset(&base[5], 255, sizeof(E));
        strong = false;
        checked++;
        int result = -1;
        if (support(G, Y, 5)) {
            result = solve(G, Y);
            if (result == 1023) {
                strong = true;
                slow++;
                result = solve(G, Y);
            }
        }
        cout << cur << " " << (strong ? "strong" : "weak") << " " << result << endl;
        assert(result != 1023);
    }
    cout << "Excluded " << checked << " matrices, " << slow << " needed strong tests." << endl;
}
