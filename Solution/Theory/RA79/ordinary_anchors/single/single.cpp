#include <bits/stdc++.h>
using namespace std;
#ifndef HIGH_COUNT
#define HIGH_COUNT 6
#endif
constexpr int N = HIGH_COUNT;
static_assert(4 <= N && N <= 6);
constexpr int ternary = N == 6 ? 729 : (N == 5 ? 243 : 81);
constexpr int all_signs = (1 << (2 * N)) - 1;
// The second pass also prescribes the generic row of the return middle W,
// and conditions on arbitrary single ordinary points in the return test.
bool refine, highOnly;
// In family mode every listed high profile occurs for some representative,
// allowing either sign at a singleton. Otherwise these lists are upper bounds.
bool family;
set<pair<int, int>> previous, extensions;
using P = array<int, 8>;
using L = vector<P>;
using B = bitset<384>;
bool T(int c, int b, int a) {
    if (max({a, b, c}) <= 2)
        return c == b && a != c;
    if (min({a, b, c}) >= 3)
        return c != b || c == a;
    return true;
}
// If x < y, every support containing x but missing y must contain a
// signed tail at y. A double hit has both signs represented by the
// chosen columns. A singleton may use a replacement for the other sign.
int targets[N];
vector<P> options[N];
int row(P x) {
    int t = 0;
    for (int i = 0; i < N; i++)
        if (x[i] < 3)
            t |= 1 << i;
    return t;
}
bool order(P x, P y) {
    int reach = row(y);
    for (int i = 0; i < N; i++) {
        if (y[i] == 3)
            continue;
        if (family && __builtin_popcount(row(y)) == 2) {
            int common = (1 << N) - 1;
            for (const P &z : options[i])
                common &= row(z);
            reach |= common;
        } else {
            reach |= targets[i];
        }
        if (N < 6 && __builtin_popcount(row(y)) == 1) {
            for (const P &z : options[i])
                if (!(row(x) & ~(reach | row(z))))
                    return true;
            return false;
        }
    }
    return !(row(x) & ~reach);
}
bool edge(P x, P y, int c, int m) {
    if ((c == 3 && !order(x, y)) || (c == 4 && !order(y, x)))
        return false;
    if (c <= 2)
        for (int i = 0; i < N; i++)
            if (x[i] <= 2 && y[i] <= 2)
                if (count(x.begin(), x.begin() + N, 3) == (N - 1) ||
                    count(y.begin(), y.begin() + N, 3) == (N - 1))
                    return false;
    for (int k = 0; k < m; k++)
        if (!T(c, y[k], x[k]))
            return false;
    return true;
}
int hits(P x) { return N - count(x.begin(), x.begin() + N, 3); }
vector<pair<int, int>> need[5];
// A prefix of N high labels, or N+1 labels including the low.
// The unique blue value in each such position receives ternary digit 0.
int key(P x, int m) {
    int a = 0;
    for (int i = 0; i < m; i++)
        a = a * 3 + (x[i] < 3 ? x[i] : 0);
    return a;
}
int code[8][2187];
// Edges projected to prefixes are stored as masks with bit c for label c.
struct E {
    unsigned char a[140][140];
    bool add(E const &o) {
        bool ch = false;
        for (int i = 0; i < 140; i++)
            for (int j = 0; j < 140; j++) {
                if ((a[i][j] | o.a[i][j]) != a[i][j])
                    ch = true;
                a[i][j] |= o.a[i][j];
            }
        return ch;
    }
    bool meet(E const &o) {
        bool ch = false;
        for (int i = 0; i < 140; i++)
            for (int j = 0; j < 140; j++) {
                if ((a[i][j] & o.a[i][j]) != a[i][j])
                    ch = true;
                a[i][j] &= o.a[i][j];
            }
        return ch;
    }
};
E base[N + 2], imageE;
unsigned char needL[45];
// Condition on a fixed ordinary point of profile x in slot 0. The other
// slots have a profile p[i] and a label a[i] towards that point.
// R collects edges projected back to ordinary profiles. Return false to
// skip this optional test if there are more than 384 slots.
bool anchorAC(int x, L const &G, L const &Y, int id[], B A[][5], B live, B R[][5]) {
    int n = Y.size();
    int p[384], a[384], r = 1, gen[N + 2];
    p[0] = x;
    a[0] = 0;
    for (int i = 0; i < n; i++)
        if (live[i])
            for (int c = 1; c <= 4; c++)
                if (A[i][c][x]) {
                    if (r >= 384)
                        return false;
                    p[r] = i;
                    a[r] = c;
                    r++;
                }
    auto rev = [](int v) { return v <= 2 ? 3 - v : 7 - v; };
    for (int k = 0; k < (int)G.size(); k++) {
        int j = 1;
        while (j < r && (p[j] != id[k] || a[j] != rev(Y[x][k])))
            j++;
        if (j == r)
            return true;
        gen[k] = j;
    }
    B D[384][5], fresh;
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
        if (!fresh[0])
            return true;
        for (int k = 0; k < (int)G.size(); k++)
            if (!fresh[gen[k]] || !D[gen[k]][3][gen[k]])
                return true;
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
                        if (D[i][c][j])
                            R[p[i]][c].set(p[j]);
    return true;
}
// Require all edges to generic profiles and all legal binary witnesses.
// If feasible, collect the surviving ordinary edges in imageE.
bool support(L G, L &Y, int m, int h = -1, int d = -1) {
    int n = Y.size();
    assert(n <= 384);
    int highIndex[384], lowIndex[384];
    for (int i = 0; i < n; i++) {
        highIndex[i] = code[N][key(Y[i], N)];
        if (m >= N + 1)
            lowIndex[i] = code[N + 1][key(Y[i], N + 1)];
    }
    int id[N + 2];
    for (int k = 0; k < (int)G.size(); k++) {
        id[k] = find_if(Y.begin(), Y.end(),
                        [&](P y) { return equal(y.begin(), y.begin() + m, G[k].begin()); }) -
                Y.begin();
        if (id[k] == n)
            return false;
    }
    B A[384][5], live;
    for (int i = 0; i < n; i++) {
        live.set(i);
        for (int j = 0; j < n; j++)
            for (int c = 1; c <= 4; c++)
                if ((base[N].a[highIndex[i]][highIndex[j]] >> c & 1) &&
                    (m == N || base[N + 1].a[lowIndex[i]][lowIndex[j]] >> c & 1) &&
                    edge(Y[i], Y[j], c, m))
                    A[i][c].set(j);
    }
    // An ordinary singleton can request the opposite sign from a different
    // representative of the same unsigned class. With six classes its
    // unsigned targets are fixed. With four or five, use the replacement lists.
    B alts[N];
    for (int j = 0; j < N; j++)
        for (int i = 0; i < n; i++) {
            if (Y[i][j] < 3)
                continue;
            bool allowed = row(Y[i]) == targets[j];
            if (N < 6)
                allowed = any_of(options[j].begin(), options[j].end(), [&](const P &y) {
                    return equal(y.begin(), y.begin() + N, Y[i].begin());
                });
            if (allowed)
                alts[j].set(i);
        }
    vector<B> required[N];
    if (family)
        for (int j = 0; j < N; j++)
            for (const P &z : options[j]) {
                B possible;
                for (int i = 0; i < n; i++)
                    if (equal(z.begin(), z.begin() + N, Y[i].begin()) ||
                        (hits(z) == 1 && row(z) == row(Y[i])))
                        possible.set(i);
                required[j].push_back(possible);
            }
    bool change = true;
    while (change) {
        change = false;
        for (int i = 0; i < n; i++)
            if (live[i]) {
                bool ok = true;
                for (int k = 0; k < (int)G.size(); k++)
                    if (!A[i][Y[i][k]][id[k]])
                        ok = false;
                for (int c = 1; c <= 4; c++)
                    if ((A[i][c] & live).none())
                        ok = false;
                if (hits(Y[i]) == 1)
                    for (int j = 0; j < N; j++)
                        if (Y[i][j] < 3 && (A[i][3 - Y[i][j]] & live & alts[j]).none())
                            ok = false;
                if (family)
                    for (int j = 0; j < N; j++) {
                        B reachable = A[i][Y[i][j]];
                        if (hits(Y[i]) == 1 && Y[i][j] < 3)
                            reachable |= A[i][3 - Y[i][j]];
                        for (const B &b : required[j])
                            if ((b & reachable & live).none())
                                ok = false;
                    }
                if (!ok) {
                    live.reset(i);
                    change = true;
                }
            }
        for (int k = 0; k < (int)G.size(); k++)
            if (!live[id[k]] || !A[id[k]][3][id[k]])
                return false;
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
    // A projection from a fixed profile x is necessary for every incident
    // edge. If x occurs, the chosen point must have a red successor.
    if (highOnly || (refine && m == N + 2)) {
        vector<int> priority;
        if (N < 6)
            for (int k = 0; k < (int)G.size(); k++)
                priority.push_back(id[k]);
        for (int i = 0; i < n; i++)
            priority.push_back(i);
        B done;
        for (int x : priority)
            if (live[x] && !done[x]) {
                done.set(x);
                B R[384][5];
                if (!anchorAC(x, G, Y, id, A, live, R))
                    continue;
                if (R[x][1].none()) {
                    if (find(id, id + G.size(), x) != id + G.size())
                        return false;
                    live.reset(x);
                    continue;
                }
                if (h >= 0 && ((x == id[h] && (!R[x][d][id[N]] || !R[x][3][id[N + 1]])) ||
                               (x == id[N + 1] && !R[x][3][id[N]])))
                    return false;
                for (int i = 0; i < n; i++)
                    for (int c = 1; c <= 4; c++) {
                        A[x][c][i] = R[x][c][i];
                        A[i][c][x] = R[i][c][x];
                    }
            }
        for (int k = 0; k < (int)G.size(); k++)
            if (!live[id[k]] || !A[id[k]][3][id[k]])
                return false;
    }
    if (h >= 0 && !A[id[h]][d][id[N]])
        return false;
    if (refine && h >= 0 && (!A[id[h]][3][id[N + 1]] || !A[id[N + 1]][3][id[N]]))
        return false;
    for (int i = 0; i < n; i++)
        if (live[i]) {
            if (m == N + 1)
                needL[highIndex[i]] |= 1 << Y[i][N];
            for (int c = 1; c <= 4; c++) {
                B can = A[i][c] & live;
                for (int j = can._Find_first(); j < n; j = can._Find_next(j))
                    imageE.a[m == N + 2 ? lowIndex[i] : highIndex[i]]
                            [m == N + 2 ? lowIndex[j] : highIndex[j]] |= 1 << c;
            }
        }
    L z;
    for (int i = 0; i < n; i++)
        if (live[i])
            z.push_back(Y[i]);
    Y = z;
    return true;
}
// Allowed return labels on the simultaneous contact of sign d from H_i to L.
int opt(P x, int i, int d) {
    if (x[i] != 3 && x[N] != 4 && (x[i] != d || x[N] != 3 - d))
        return 0;
    int opt = 6 + 8 * (x[N] != 4) + 16 * (x[i] != 3);
    if (x[N] < 3)
        opt &= ~(1 << x[N]);
    if (x[i] < 3) {
        opt &= ~(1 << x[i]);
        if (hits(x) == 1)
            opt &= ~6;
    }
    return opt;
}

// Choose the return labels at the N high and one low generic profiles.

bool ret(L &G, L &Y, int i, int d, int k = 0) {
    if (k == N + 1) {
        L Z;
        for (P y : Y) {
            for (int e = opt(y, i, d); e; e &= e - 1) {
                y[N + 1] = __builtin_ctz(e);
                bool ok = true;
                for (int j = 0; j < N + 1; j++) {
                    if (!T(y[j], G[j][N + 1], y[N + 1]))
                        ok = false;
                    // If y has one red sign to both W and a high H_j,
                    // the generic sample of H_j must be above W.
                    if (N < 6 && j < N && y[j] < 3 && y[j] == y[N + 1] && G[j][N + 1] != 4)
                        ok = false;
                }
                if (ok)
                    Z.push_back(y);
            }
        }

        // In the first pass W is only a column. In the second pass try its
        // generic profile w, including its necessarily blue self-label.
        if (!refine)
            return support(G, Z, N + 2, i, d);
        bool ans = false;
        for (P w : Z)
            if (w[N + 1] >= 3) {
                bool ok = true;
                for (P g : G)
                    if (!edge(g, w, g[N + 1], N + 2))
                        ok = false;
                if (!ok)
                    continue;
                L R;
                for (P z : Z)
                    if (edge(z, w, z[N + 1], N + 2))
                        R.push_back(z);
                G.push_back(w);
                if (support(G, R, N + 2, i, d))
                    ans = true;
                G.pop_back();
            }
        return ans;
    }
    bool ans = false;
    for (int e = opt(G[k], i, d); e; e &= e - 1) {
        G[k][N + 1] = __builtin_ctz(e);
        bool ok = true;
        for (int j = 0; j < k; j++)
            if (!T(G[k][j], G[j][N + 1], G[k][N + 1]) || !T(G[j][k], G[k][N + 1], G[j][N + 1]))
                ok = false;
        if (ok && ret(G, Y, i, d, k + 1))
            ans = true;
    }
    return ans;
}
// Enumerate one low probe at a time with arbitrary high profile and incoming labels.
// Its mandatory returns arise from either independent order of sampling.
// For each such return, union the surviving projections, then intersect the unions.

int solve(L &G, L &Y) {
    int good = 0;
    extensions.clear();
    unsigned char allowedLow[45][45] = {}, matches[N][45] = {};
    auto idx = [](P x) { return code[N][key(x, N)]; };
    E joins[N][3] = {};
    unsigned char lg[45] = {};
    for (P l : Y)
        if (hits(l) >= 1) {
            l[N] = 4;
            G.push_back(l);
            for (int mask = 0; mask < ternary; mask++) {
                int u = mask;
                for (int i = 0; i < N; i++) {
                    int a = u % 3 + 1;
                    G[i][N] = a == 3 ? 4 : a;
                    u /= 3;
                }
                if (refine && !previous.count({key(l, N), mask}))
                    continue;
                bool ok = true;
                for (int i = 0; i < N + 1; i++)
                    for (int j = 0; j < N + 1; j++)
                        if (!T(G[i][j], G[j][N], G[i][N]))
                            ok = false;
                if (!ok)
                    continue;
                L Z;
                for (P y : Y)
                    for (int a : {1, 2, 4}) {
                        y[N] = a;
                        bool ok = edge(y, l, a, N);
                        for (int j = 0; j < N + 1; j++)
                            if (!T(y[j], G[j][N], a))
                                ok = false;
                        if (ok)
                            Z.push_back(y);
                    }
                assert(Z.size() <= 140);
                for (int z = 0; z < (int)Z.size(); z++)
                    code[N + 1][key(Z[z], N + 1)] = z;
                memset(&base[N + 1], 255, sizeof(E));
                bool pass[N][3] = {};
                bool changed = true;
                while (changed && ok) {
                    changed = false;
                    if (!support(G, Z, N + 1)) {
                        ok = false;
                        break;
                    }
                    for (int i = 0; i < N && ok; i++)
                        for (int d : {1, 2})
                            if ((G[i][N] == d || G[N][i] == 3 - d)) {
                                imageE = E{};
                                pass[i][d] = ret(G, Z, i, d);
                                if (!pass[i][d]) {
                                    ok = false;
                                    break;
                                }
                                changed |= base[N + 1].meet(imageE);
                            }
                }
                if (!ok)
                    continue;
                memset(needL, 0, sizeof needL);
                imageE = E{};
                if (!support(G, Z, N + 1))
                    continue;
                for (int j = 0; j < 45; j++) {
                    lg[j] |= needL[j];
                    allowedLow[j][idx(l)] |= needL[j];
                }
                extensions.insert({key(l, N), mask});
                E temp = base[N + 1];
                for (int i = 0; i < N; i++)
                    for (int d : {1, 2}) {
                        base[N + 1] = temp;
                        if (!pass[i][d]) {
                            imageE = E{};
                            if (!ret(G, Z, i, d))
                                continue;
                            base[N + 1].meet(imageE);
                        }
                        imageE = E{};
                        auto zz = Z;
                        if (!support(G, zz, N + 1))
                            continue;
                        joins[i][d].add(imageE);
                        good |= 1 << (2 * i + d - 1);
                        matches[i][idx(l)] |= 1 << d;
                    }
            }
            G.pop_back();
        }
    // A high generic point can use an arbitrarily low probe of either sign.
    // The low probe can vary with the point, but its high profile can be fixed.
    if (good == all_signs)
        for (int i = 0; i < N; i++)
            for (int d : {1, 2}) {
                bool possible = false;
                for (P l : Y)
                    if ((allowedLow[idx(G[i])][idx(l)] & matches[i][idx(l)]) >> d & 1)
                        possible = true;
                if (!possible)
                    return -2;
            }
    // Project to N high coordinates, retaining every actual edge.
    bool changed = false;
    for (int i = 0; i < N; i++)
        for (int d : {1, 2})
            changed |= base[N].meet(joins[i][d]);
    for (P x : Y) {
        int v = code[N][key(x, N)];
        if ((lg[v] & 6) != 6)
            for (int j = 0; j < 45; j++) {
                if (base[N].a[v][j])
                    changed = true;
                base[N].a[v][j] = base[N].a[j][v] = 0;
            }
    }
    if (good == all_signs && changed) {
        if (!support(G, Y, N))
            return -1;
        return solve(G, Y);
    }
    // A high-generic point admitting a low probe of an unwanted
    // high profile q would give both a contact and a low extension at q.
    if (family && good == all_signs) {
        bool multiple = false, outside = false;
        for (const P &l : Y) {
            if (hits(l) > 1)
                for (int mask = 0; mask < ternary; mask++)
                    if (extensions.count({key(l, N), mask}))
                        multiple = true;
            for (int i = 0; i < N; i++)
                if (l[i] == 3 && (allowedLow[idx(G[i])][idx(l)] & matches[i][idx(l)] & 6))
                    outside = true;
        }
        cout << "exceptions " << multiple << " " << outside << endl;
    }
    return good;
}

// For four or five supports we also run a high-only pass, conditioning on each
// possible ordinary profile and repeating until no projected edge is lost.
bool highPass(const L &G, L &Y) {
    while (true) {
        imageE = E{};
        if (!support(G, Y, N))
            return false;
        if (!base[N].meet(imageE))
            return true;
    }
}

// For six supports, start with all compatible ordinary profiles.
L initial(const L &G) {
    L Y;
    for (int j = 0; j < ternary; j++) {
        P x{};
        int r = j;
        for (int i = 0; i < N; i++) {
            x[i] = r % 3 + 1;
            r /= 3;
        }
        if (!hits(x) || count(x.begin(), x.end(), 1) > 1 || count(x.begin(), x.end(), 2) > 1)
            continue;
        bool ok = true;
        for (int i = 0; i < N; i++)
            if (!edge(x, G[i], x[i], N))
                ok = false;
        if (ok)
            Y.push_back(x);
    }
    return Y;
}

P readRow(istream &in) {
    P x{};
    string a;
    in >> a;
    assert(a.size() == N);
    for (int i = 0; i < N; i++) {
        assert(a[i] >= '1' && a[i] <= '3');
        x[i] = a[i] - '0';
    }
    return x;
}

L readList(istream &in) {
    int n = 0;
    in >> n;
    assert(n > 0 && n <= 45);
    L rows;
    for (int i = 0; i < n; i++)
        rows.push_back(readRow(in));
    return rows;
}

int main(int argc, char **argv) {
    string mode = argc > 1 ? argv[1] : "full";
    assert(mode == "high" || mode == "first" || mode == "full");
    highOnly = mode == "high";
    family = argc > 2 && string(argv[2]) == "family";
    assert(!family || N == 4);
    for (int c = 1; c <= 4; c++)
        for (int a = 1; a <= 4; a++)
            for (int b = 1; b <= 4; b++)
                if (T(c, b, a))
                    need[c].push_back({a, b});
    string line;
    for (int cur = 0; getline(cin, line); cur++) {
        istringstream in(line);
        L G, Y;
        for (int j = 0; j < N; j++) {
            G.push_back(readRow(in));
            targets[j] = row(G.back());
        }
        if (N < 6) {
            Y = readList(in);
            for (int j = 0; j < N; j++)
                options[j] = readList(in);
        } else {
            Y = initial(G);
        }
        in >> ws;
        assert(in.eof());
        assert(Y.size() <= 45);
        for (int z = 0; z < (int)Y.size(); z++)
            code[N][key(Y[z], N)] = z;
        memset(&base[N], 255, sizeof(E));
        refine = false;
        int v;
        if (highOnly)
            v = highPass(G, Y) ? all_signs : -4;
        else
            v = support(G, Y, N) ? solve(G, Y) : -4;
        if (!highOnly && v == all_signs) {
            cout << "first " << cur << " " << v << " " << extensions.size() << " " << Y.size()
                 << endl;
            if (mode == "full") {
                previous = extensions;
                refine = true;
                v = solve(G, Y);
                cout << "second " << cur << " " << v << " " << extensions.size() << " " << Y.size()
                     << endl;
            }
        }
        if (v == all_signs) {
            for (P x : Y) {
                for (int j = 0; j < N; j++)
                    cout << x[j];
                cout << " ";
                for (P y : Y)
                    cout << "0123456789abcdef"[(base[N].a[code[N][key(x, N)]][code[N][key(y, N)]] >>
                                                1) &
                                               15];
                cout << endl;
            }
        }
        cout << "end " << cur << " " << v << " ";
        for (int i = 0; i < N; i++) {
            for (int j = 0; j < N; j++)
                cout << G[i][j];
            cout << " ";
        }
        cout << endl;
    }
}
