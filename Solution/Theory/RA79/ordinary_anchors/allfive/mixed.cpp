#include <bits/stdc++.h>
using namespace std;
int sz(int m) { return __builtin_popcount(m); }
using P = array<int, 7>;
bool T(int c, int b, int a) {
    if (max({a, b, c}) <= 2)
        return c == b && a != c;
    if (min({a, b, c}) >= 3)
        return c != b || c == a;
    return true;
}
P G[5], F[5];
int A[7], S[5], H[5], m;
int opts[32][32];
// F contains low labels at the five high generic rows. A singleton
// low label uses digit 1 regardless of sign. Red overlap in such a
// position is impossible.
int dom(int j, int i, int k) {
    int x = G[j][i], y = F[j][k];
    if (x < 3 && y < 3) {
        if (x != F[i][k] || x == y || sz(S[i]) == 1 || sz(S[j]) == 1)
            return 0;
        return 24;
    }
    if (x < 3)
        return sz(H[j]) == 1 ? 16 : 16 | (1 << (3 - x));
    if (y < 3)
        return sz(S[j]) == 1 ? 8 : 8 | (1 << (3 - y));
    return 6;
}
int C[5];
struct Mark {
    P a;
    int B;
};
vector<Mark> available[5][7];
bool ret(int i, int k, int t = 0, int B = 0) {
    if (!t)
        B = 1 << i;
    if (sz(B) > 2)
        return false;
    if (t == 5) {
        for (int j = 0; j < 5; j++)
            if (C[j] == 4 && (B & ~H[j]))
                return false;
        Mark z{};
        for (int j = 0; j < 5; j++)
            z.a[j] = C[j];
        z.B = B;
        available[i][k].push_back(z);
        return true;
    }
    bool found = false;
    for (int d = dom(t, i, k); d; d &= d - 1) {
        int c = C[t] = __builtin_ctz(d);
        bool ok = true;
        for (int j = 0; j < t; j++)
            if (!T(G[t][j], C[j], c) || !T(G[j][t], c, C[j]))
                ok = false;
        if (ok && ret(i, k, t + 1, B | (c == 3 ? 1 << t : 0)))
            found = true;
    }
    return found;
}
struct Req {
    int j, l, a, b;
};
using B = bitset<1024>;
struct WMark {
    P c;
    B can[5];
};
struct XRow {
    int q, u;
    P s, r;
};
int availQ[32][32][244];
int availX[7][244];
int code(P s) {
    int v = 0;
    for (int i = 0; i < 5; i++)
        v = v * 3 + (s[i] == 3 ? 0 : s[i]);
    return v;
}
int flip(int a) { return a < 3 ? 3 - a : 7 - a; }
vector<XRow> baseRows;
void pre() {
    baseRows.clear();
    for (int q = 1; q < 32; q++)
        if (sz(q) <= 2)
            for (int d = 1; d <= 2; d++) {
                P s{};
                int a = d;
                for (int j = 0; j < 5; j++)
                    if (q >> j & 1) {
                        s[j] = a;
                        a = 3 - a;
                    } else
                        s[j] = 3;
                bool ok = true;
                for (int j = 0; j < 5; j++)
                    if (s[j] < 3) {
                        if ((q & H[j]) && (sz(q) == 1 || sz(H[j]) == 1))
                            ok = false;
                        for (int i = 0; i < 5; i++)
                            if (!T(s[j], G[j][i], s[i]))
                                ok = false;
                    }
                if (ok)
                    baseRows.push_back({q, 0, s, {}});
            }
}
// Choose ordinary witnesses of all red-red requests on generic edges.
// Every chosen mark vector must allow every request. Each witness
// profile must work with some surviving vector at each contact.
bool cross() {
    vector<XRow> X;
    B E[5][5];

    for (auto &profile : baseRows) {
        int q = profile.q;
        auto &s = profile.s;
        int key = code(s);
        int force = 0;
        for (int k = 0; k < m; k++)
            if (!(availX[k][key] & 16))
                force |= 1 << k;
        if (sz(force) > 2)
            continue;
        for (int u = 1; u < 1 << m; u++)
            if (!(force & ~u) && sz(u) <= 2)
                for (int d = 1; d <= (u ? 2 : 1); d++) {
                    P r{};
                    int c = d;
                    bool ok = true;
                    for (int k = 0; k < m; k++) {
                        if (u >> k & 1) {
                            r[k] = c;
                            c = 3 - c;
                            if (!(availX[k][key] >> r[k] & 1))
                                ok = false;
                        } else
                            r[k] = 4;
                    }
                    if (!ok)
                        continue;
                    for (int j = 0; j < 5; j++)
                        if (s[j] < 3 && (u & S[j])) {
                            if (sz(S[j]) == 1 || (sz(u) == 1))
                                ok = false;
                            for (int k = 0; k < m; k++)
                                if (!T(s[j], F[j][k], r[k]))
                                    ok = false;
                        }
                    if (!ok)
                        continue;
                    int z = X.size();
                    assert(z < 1024);
                    for (int j = 0; j < 5; j++)
                        for (int c = 1; c <= 2; c++) {
                            bool pass = true;
                            if (q & H[j]) {
                                if (sz(q) == 1 || sz(H[j]) == 1)
                                    pass = false;
                                for (int i = 0; i < 5; i++)
                                    if (!T(c, s[i], G[j][i]))
                                        pass = false;
                            }
                            if (u & S[j]) {
                                if (sz(S[j]) == 1 || (sz(u) == 1))
                                    pass = false;
                                for (int i = 0; i < m; i++)
                                    if (!T(c, r[i], F[j][i]))
                                        pass = false;
                            }
                            if (pass)
                                E[j][c].set(z);
                        }
                    X.push_back({q, u, s, r});
                }
    }
    vector<Req> req;
    for (int j = 0; j < 5; j++)
        for (int l = 0; l <= j; l++) {
            for (int c : {G[j][l], flip(G[l][j])})
                for (int a : {1, 2})
                    for (int b : {1, 2})
                        if (T(c, b, a)) {
                            if ((E[j][a] & E[l][b]).none())
                                return false;
                            req.push_back({j, l, a, b});
                        }
        }
    vector<vector<WMark>> vec;
    for (int k = 0; k < m; k++)
        for (int i = 0; i < 5; i++)
            if (A[k] >> i & 1) {
                vector<WMark> V;
                for (auto &mark : available[i][k]) {
                    auto &v = mark.a;
                    WMark w{};
                    w.c = v;
                    for (int z = 0; z < X.size(); z++) {
                        auto &x = X[z];
                        int a = x.s[i], b = x.r[k];
                        int dom = 0;
                        if (a < 3 && !(mark.B & ~x.q))
                            dom |= 16;
                        if (b < 3)
                            dom |= 8;
                        if (a == 3 && b == 4)
                            dom |= 6;
                        if (a < 3 && b == 4 && sz(x.q) == 2)
                            dom |= 1 << (3 - a);
                        if (a == 3 && b < 3 && (sz(x.u) == 2))
                            dom |= 1 << (3 - b);
                        for (; dom; dom &= dom - 1) {
                            int c = __builtin_ctz(dom);
                            bool ok = true;
                            for (int j = 0; j < 5; j++)
                                if (!T(x.s[j], v[j], c))
                                    ok = false;
                            if (ok)
                                w.can[c].set(z);
                        }
                    }
                    if (w.can[3].any() && w.can[4].any())
                        V.push_back(w);
                }
                if (V.empty())
                    return false;
                vec.push_back(move(V));
            }
    vector<B> choices;
    for (auto d : req)
        choices.push_back(E[d.j][d.a] & E[d.l][d.b]);
    bool changed = true;
    while (changed) {
        changed = false;
        for (auto &V : vec) {
            vector<B> joined(req.size());
            for (int t = V.size() - 1; t >= 0; t--) {
                auto &w = V[t];
                auto &v = w.c;
                bool ok = true;
                for (int r = 0; r < req.size(); r++) {
                    auto [j, l, a, b] = req[r];
                    B mask = w.can[3] | w.can[4];
                    for (int c = 1; c <= 2; c++)
                        if (T(a, c, v[j]) && T(b, c, v[l]))
                            mask |= w.can[c];
                    if ((mask & choices[r]).none()) {
                        ok = false;
                        break;
                    }
                    joined[r] |= mask;
                }
                if (!ok) {
                    swap(V[t], V.back());
                    V.pop_back();
                    changed = true;
                }
            }
            if (!V.size())
                return false;
            for (int r = 0; r < req.size(); r++) {
                if ((choices[r] & ~joined[r]).any())
                    changed = true;
                choices[r] &= joined[r];
                if (choices[r].none())
                    return false;
            }
        }
    }
    return true;
}
bool test() {
    for (int i = 0; i < 5; i++)
        for (int k = 0; k < m; k++)
            available[i][k].clear();
    for (int j = 0; j < 5; j++)
        for (int i = 0; i < 5; i++)
            if (H[j] >> i & 1) {
                if ((S[j] & S[i]) && (sz(S[j]) == 1 || sz(S[i]) == 1))
                    return false;
                for (int k = 0; k < m; k++)
                    if (!T(G[j][i], F[i][k], F[j][k]))
                        return false;
            }
    for (int k = 0; k < m; k++) {
        int pos = 0, ones = 0;
        for (int i = 0; i < 5; i++)
            if (A[k] >> i & 1) {
                if (F[i][k] == 1)
                    pos |= 1 << i;
                if (sz(S[i]) == 1)
                    ones |= 1 << i;
            }
        if (sz(A[k]) + sz(ones) > 4)
            return false;
        bool allowed = false;
        memset(availX[k], 0, sizeof(availX[k]));
        for (int a = ones;; a = (a - 1) & ones) {
            if (opts[A[k]][(pos & ~ones) | a]) {
                allowed = true;
                for (int w = 0; w < 244; w++)
                    availX[k][w] |= availQ[A[k]][(pos & ~ones) | a][w];
            }
            if (!a)
                break;
        }
        if (!allowed)
            return false;
        for (int i = 0; i < 5; i++)
            if (A[k] >> i & 1)
                if (!ret(i, k))
                    return false;
    }

    return cross();
}
int main() {
    int id;
    while (cin >> id) {
        string text;
        for (int i = 0; i < 5; i++) {
            cin >> text;
            H[i] = 0;
            for (int j = 0; j < 5; j++) {
                G[i][j] = text[j] - '0';
                if (G[i][j] < 3)
                    H[i] |= 1 << j;
            }
        }
        int r, n;
        cin >> r >> n;
        memset(opts, 0, sizeof(opts));
        memset(availQ, 0, sizeof(availQ));
        pre();
        while (r--) {
            string a, b;
            cin >> a >> b;
            int mask = 0, pos = 0;
            for (int i = 0; i < 5; i++)
                if (a[i] != '4') {
                    mask |= 1 << i;
                    if (a[i] == '1')
                        pos |= 1 << i;
                }
            opts[mask][pos] = 1;
            int size;
            cin >> size;
            while (size--) {
                string x;
                cin >> x;
                P s{};
                for (int i = 0; i < 5; i++)
                    s[i] = x[i] - '0';
                availQ[mask][pos][code(s)] |= 1 << (x[5] - '0');
            }
        }

        while (n--) {
            cin >> m;
            assert(m == 5 || m == 6);
            memset(S, 0, sizeof(S));
            for (int j = 0; j < m; j++) {
                cin >> A[j];
                for (int i = 0; i < 5; i++)
                    if (A[j] >> i & 1)
                        S[i] |= 1 << j;
            }
            int d = 0;
            for (int i = 0; i < 5; i++)
                if (sz(S[i]) == 2)
                    d++;
            for (int p = 0; p < (1 << d); p++) {
                int b = p;
                for (int i = 0; i < 5; i++) {
                    int t = 0;
                    for (int k = 0; k < m; k++)
                        F[i][k] = S[i] >> k & 1 ? (++t) : 4;
                    if (t == 2) {
                        if (b & 1)
                            for (int k = 0; k < m; k++)
                                if (F[i][k] < 3)
                                    F[i][k] = 3 - F[i][k];
                        b >>= 1;
                    }
                }
                if (test()) {
                    cout << id << " " << m;
                    for (int i = 0; i < 5; i++) {
                        cout << " ";
                        for (int k = 0; k < m; k++)
                            cout << F[i][k];
                    }
                    cout << "\n";
                }
            }
        }
        cout << "end " << id << endl;
    }
}
