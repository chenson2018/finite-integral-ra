// Released under Apache 2.0 license as described in the file LICENSE.
#include <bits/stdc++.h>
using namespace std;
int n, m, k;
using P = array<int, 12>;
using R = vector<P>;
using B = bitset<256>;
R G;
bool T(int c, int b, int a) {
    if (max({a, b, c}) <= 2)
        return c == b && a != c;
    if (min({a, b, c}) >= 3)
        return c != b || c == a;
    return true;
}
bool overlap(const P &x, const P &y, int i, int j) {
    bool single = 0;
    int a = 0, b = 0;
    for (int t = i; t < j; t++) {
        if (x[t] < 3)
            a++;
        if (y[t] < 3)
            b++;
        if (x[t] < 3 && y[t] < 3)
            single = true;
    }
    return single && (a == 1 || b == 1);
}
bool edge(const P &x, const P &y, int c, int s) {
    if (c <= 2 && (overlap(x, y, 0, n) || overlap(x, y, n, k)))
        return false;
    for (int i = 0; i < s; i++)
        if (!T(c, y[i], x[i]))
            return false;
    return true;
}
bool fits(const P &x, int s) {
    for (int j = 0; j < k; j++)
        if (!edge(x, G[j], x[j], s))
            return false;
    return true;
}
vector<pair<int, int>> need[5];
int opt(P x, int h, int l, int d) {
    if (x[h] < 3 && x[l] < 3 && (x[h] != d || x[l] != 3 - d))
        return 0;
    return 6 + 8 * (x[l] < 3) + 16 * (x[h] < 3);
}
struct Pair {
    int h, l, d;
    R vectors;
};
void ret(Pair &p, P &a, int r = 0, int mask = 0) {
    if (r == k) {
        p.vectors.push_back(a);
        return;
    }
    if (r == n)
        mask = 0;
    for (int m = opt(G[r], p.h, p.l, p.d) & ~mask; m; m &= m - 1) {
        int c = __builtin_ctz(m);
        a[r] = c;
        bool ok = true;
        for (int j = 0; j < r; j++)
            if (!T(G[r][j], a[j], c) || !T(G[j][r], c, a[j])) {
                ok = false;
                break;
            }
        if (ok)
            ret(p, a, r + 1, mask | (c <= 2 ? 1 << c : 0));
    }
}
bool distinguish(R &Y) {
    for (int i = 0; i < k; i++)
        for (int j = 0; j < i; j++)
            if ((i < n) == (j < n)) {
                bool found = false;
                for (P x : Y)
                    if ((x[i] <= 2) != (x[j] <= 2))
                        found = true;
                if (!found)
                    return false;
            }
    return true;
}
B base[256][5], out[256][5];
int keypos[200000];
int indexOf(const P &x) {
    int a = 0;
    for (int j = 0; j < k; j++)
        a = 3 * a + (x[j] <= 2 ? x[j] : 0);
    return keypos[a];
}
bool check(R &Y, int s) {
    int q = Y.size();
    assert(q <= 256);
    int id[12];
    for (int j = 0; j < k; j++) {
        id[j] = find_if(Y.begin(), Y.end(),
                        [&](P y) { return equal(y.begin(), y.begin() + s, G[j].begin()); }) -
                Y.begin();
        if (id[j] == q)
            return false;
    }
    int key[256];
    for (int i = 0; i < q; i++)
        key[i] = indexOf(Y[i]);
    B A[256][5], live;
    for (int i = 0; i < q; i++) {
        live.set(i);
        for (int j = 0; j < q; j++)
            for (int c = 1; c <= 4; c++)
                if (base[key[i]][c][key[j]] && edge(Y[i], Y[j], c, s))
                    A[i][c].set(j);
    }
    // A second representative of class j must miss j and avoid
    // collisions with all other classes at its end.
    B alts[12];
    for (int j = 0; j < k; j++)
        for (int i = 0; i < q; i++) {
            if (Y[i][j] < 3)
                continue;
            bool ok = true;
            for (int r = 0; r < k; r++)
                if ((r < n) == (j < n) && r != j) {
                    for (int z = 0; z < s; z++)
                        if (Y[i][z] < 3 && Y[i][z] == G[r][z])
                            ok = false;
                }
            if (ok)
                alts[j].set(i);
        }
    // altX asks to flip the label at a singleton. altY allows any
    // label having this same unsigned status. Both refer to one new
    // representative with its profile on all the existing columns.
    B altX[256][12], altY[256][12];
    bool change = true;
    while (change) {
        change = false;
        for (int i = 0; i < q; i++)
            if (live[i]) {
                int u = 0, v = 0;
                for (int j = 0; j < k; j++)
                    if (Y[i][j] < 3)
                        (j < n ? u : v)++;
                for (int j = 0; j < k; j++)
                    if (!A[i][Y[i][j]][id[j]] || (Y[i][j] < 3 && (j < n ? u : v) == 1 &&
                                                  (A[i][3 - Y[i][j]] & live & alts[j]).none())) {
                        live.reset(i);
                        change = true;
                        break;
                    }
            }
        for (int i = 0; i < k; i++)
            if (!live[id[i]] || !A[id[i]][3][id[i]])
                return false;
        for (int i = 0; i < q; i++)
            if (live[i]) {
                int u = 0, v = 0;
                for (int j = 0; j < k; j++)
                    if (Y[i][j] < 3)
                        (j < n ? u : v)++;
                for (int j = 0; j < k; j++) {
                    B ok = A[i][Y[i][j]];
                    altX[i][j].reset();
                    if (Y[i][j] < 3 && (j < n ? u : v) == 1) {
                        altX[i][j] = A[i][3 - Y[i][j]] & alts[j] & live;
                        ok |= altX[i][j];
                    }
                    altY[i][j] = ok & alts[j] & live;
                    if (altY[i][j].none()) {
                        live.reset(i);
                        change = true;
                        break;
                    }
                }
            }
        // The new representative must be compatible with every
        // existing generic profile, and both endpoints of each actual edge.
        for (int j = 0; j < k; j++)
            for (int p = 0; p < k; p++)
                alts[j] &= altY[id[p]][j];
        for (int i = 0; i < q; i++)
            if (live[i])
                for (int l = 0; l < k; l++)
                    if (altX[i][l].any()) {
                        B can = altX[i][l] & alts[l];
                        for (int j = 0; j < q; j++)
                            if (live[j] && (can & altY[j][l]).none())
                                for (int c = 1; c <= 4; c++)
                                    if (A[i][c][j]) {
                                        A[i][c].reset(j);
                                        A[j][c <= 2 ? 3 - c : 7 - c].reset(i);
                                        change = true;
                                    }
                    }
        for (int i = 0; i < q; i++)
            if (live[i])
                for (int c : {1, 3}) {
                    B z = A[i][c] & live;
                    for (int j = z._Find_first(); j < q; j = z._Find_next(j)) {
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
    R Z;
    for (int i = 0; i < q; i++)
        if (live[i])
            Z.push_back(Y[i]);
    if (!distinguish(Z))
        return false;
    for (int i = 0; i < q; i++)
        if (live[i])
            for (int c = 1; c <= 4; c++) {
                B can = A[i][c] & live;
                for (int j = can._Find_first(); j < q; j = can._Find_next(j))
                    out[key[i]][c].set(key[j]);
            }
    Y = Z;
    return true;
}
R allowedRows;
int sweep() {
    vector<Pair> E;
    for (int h = 0; h < n; h++)
        for (int l = n; l < k; l++)
            for (int d : {1, 2})
                if (G[h][l] == d || G[l][h] == 3 - d) {
                    P a{};
                    Pair p{h, l, d, {}};
                    ret(p, a);
                    if (p.vectors.empty())
                        return 1;
                    E.push_back(p);
                }
    R Y;
    for (auto x : allowedRows)
        if (fits(x, k))
            Y.push_back(x);
    if (!distinguish(Y))
        return 2;
    assert(Y.size() <= 256);
    int sz = Y.size();
    for (int i = 0; i < sz; i++) {
        int a = 0;
        for (int j = 0; j < k; j++)
            a = 3 * a + (Y[i][j] <= 2 ? Y[i][j] : 0);
        keypos[a] = i;
        for (int c = 1; c <= 4; c++)
            base[i][c].set();
    }
    if (!check(Y, k))
        return 3;
    sort(E.begin(), E.end(), [](auto &a, auto &b) { return a.vectors.size() < b.vectors.size(); });
    // Take unions of projections over allowed return vectors, then
    // intersect with the current table and recheck saturation.
    for (int step = 0; step < 2; step++)
        for (auto &p : E) {
            for (int i = 0; i < sz; i++)
                for (int c = 1; c <= 4; c++)
                    out[i][c].reset();
            bool viable = false;
            for (auto a : p.vectors) {
                for (int j = 0; j < k; j++)
                    G[j][k] = a[j];
                R Z;
                for (P x : Y)
                    for (int mask = opt(x, p.h, p.l, p.d); mask; mask &= mask - 1) {
                        x[k] = __builtin_ctz(mask);
                        if (fits(x, k + 1))
                            Z.push_back(x);
                    }
                assert(Z.size() <= 256);
                if (check(Z, k + 1))
                    viable = true;
            }
            if (!viable)
                return 4;
            for (int i = 0; i < sz; i++)
                for (int c = 1; c <= 4; c++)
                    base[i][c] &= out[i][c];
            if (!check(Y, k))
                return 5;
        }
    return 0;
}
int main(int argc, char **argv) {
    for (int a = 1; a <= 4; a++)
        for (int b = 1; b <= 4; b++)
            for (int c = 1; c <= 4; c++)
                if (T(c, b, a))
                    need[c].push_back({a, b});
    string line;
    int cases[10] = {};
    int cur = 0;
    while (getline(cin, line)) {
        if (argc > 1 && (cur++ % atoi(argv[2]) != atoi(argv[1])))
            continue;
        istringstream input(line);
        int i, j, t;
        input >> n >> m >> i >> j >> t;
        k = n + m;
        G.assign(k, P{});
        for (auto &x : G) {
            string s;
            input >> s;
            for (int p = 0; p < k; p++)
                x[p] = s[p] == '3' && p >= n ? 4 : s[p] - '0';
        }
        assert(n <= m && n >= 4 && m <= 5);
        int nr;
        input >> nr;
        allowedRows.assign(nr, P{});
        for (P &x : allowedRows) {
            string s;
            input >> s;
            for (int i = 0; i < k; i++)
                x[i] = (i >= n && s[i] == '3') ? 4 : s[i] - '0';
        }
        assert(input);
        int r = sweep();
        cases[r]++;
        if (!r)
            cout << line << endl;
    }
    for (int x : cases)
        cerr << x << " ";
    cerr << endl;
}
