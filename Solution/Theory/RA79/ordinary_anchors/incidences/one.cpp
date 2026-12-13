#include <bits/stdc++.h>
using namespace std;
#define N 6
constexpr int ternary = 729;
constexpr int all_signs = (1 << (2 * N)) - 1;
ostringstream report;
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
bool edge(P x, P y, int c, int m) {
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
bool fixedSigns;
// Enforce all required edges to generic profiles, and every binary witness.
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
    // representative of the same unsigned class. Its generic high targets
    // are unchanged. In the final calculation their signs are fixed too.
    B alts[N];
    for (int j = 0; j < N; j++)
        for (int i = 0; i < n; i++) {
            if (Y[i][j] < 3)
                continue;
            bool ok = true;
            for (int z = 0; z < N; z++)
                if ((Y[i][z] < 3) != (G[j][z] < 3) || (fixedSigns && Y[i][z] != G[j][z]))
                    ok = false;
            if (ok)
                alts[j].set(i);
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
    if (h >= 0 && !A[id[h]][d][id[N]])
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
                for (int j = 0; j < N + 1; j++)
                    if (!T(y[j], G[j][N + 1], y[N + 1]))
                        ok = false;
                if (ok)
                    Z.push_back(y);
            }
        }

        return support(G, Z, N + 2, i, d);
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
    report.str("");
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
                bool ok = true;
                int r = 0;
                for (int i = 0; i < N; i++)
                    if (G[i][N] <= 2)
                        r++;
                if (r > 4)
                    continue;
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
                report << "low ";
                for (P g : G) {
                    for (int h = 0; h <= N; h++)
                        report << g[h];
                    report << " ";
                }
                report << "rows ";
                for (P x : Z) {
                    for (int h = 0; h <= N; h++)
                        report << x[h];
                    report << " ";
                }
                report << "\n";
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
    return good;
}

int main(int argc, char **argv) {
    assert(argc == 1 || (argc == 2 && string(argv[1]) == "fixed"));
    fixedSigns = argc == 2;
    for (int c = 1; c <= 4; c++)
        for (int a = 1; a <= 4; a++)
            for (int b = 1; b <= 4; b++)
                if (T(c, b, a))
                    need[c].push_back({a, b});
    string line;
    for (int cur = 0; getline(cin, line); cur++) {

        L G(N);
        int p = 0;
        for (auto c : line)
            if (isdigit(c)) {
                assert(p < N * N && c >= '1' && c <= '3');
                G[p / N][p % N] = c - '0';
                p++;
            }
        assert(p == N * N);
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
        assert(Y.size() <= 45);
        for (int z = 0; z < (int)Y.size(); z++)
            code[N][key(Y[z], N)] = z;
        memset(&base[N], 255, sizeof(E));
        int v = support(G, Y, N) ? solve(G, Y) : -4;
        if (v == all_signs) {
            cout << report.str();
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
