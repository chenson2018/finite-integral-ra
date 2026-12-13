#include <bits/stdc++.h>
using namespace std;
using P = array<int, 11>;
using V = vector<P>;
using B = bitset<1024>;
P G[10];
int hits(const P &x, int i) {
    int n = 0;
    for (int j = (i < 5 ? 0 : 5); j < (i < 5 ? 5 : 10); j++)
        n += x[j] < 3;
    return n;
}
bool single(const P &x, int i) { return x[i] < 3 && hits(x, i) == 1; }
bool T(int c, int b, int a) {
    if (max({a, b, c}) <= 2)
        return c == b && a != c;
    if (min({a, b, c}) >= 3)
        return c != b || c == a;
    return true;
}
bool edge(const P &x, const P &y, int c) {
    if (c > 2)
        return true;
    for (int i = 0; i < 10; i++)
        if (x[i] < 3 && y[i] < 3) {
            if (single(x, i) || single(y, i) || !T(c, y[i], x[i]))
                return false;
        }
    return true;
}
vector<pair<int, int>> need[5];
unsigned char base[200][200], image[200][200];
map<P, int> indexP;
int locate(P x) {
    x[10] = 0;
    return indexP.at(x);
}
bool sat(V &Y) {
    int n = Y.size();
    assert(n <= 1024);
    B A[1024][5], live;
    int pos[1024];
    for (int z = 0; z < n; z++)
        pos[z] = locate(Y[z]);
    B opts[10];
    int id[10];
    for (int i = 0; i < 10; i++) {
        id[i] = find(Y.begin(), Y.end(), G[i]) - Y.begin();
        if (id[i] == n)
            return false;
        for (int z = 0; z < n; z++)
            if (equal(Y[z].begin(), Y[z].begin() + 10, G[i].begin()))
                opts[i].set(z);
    }
    for (int z = 0; z < n; z++) {
        live.set(z);
        for (int w = 0; w < n; w++)
            for (int c = 1; c <= 4; c++)
                if ((base[pos[z]][pos[w]] >> c & 1) && T(c, Y[w][10], Y[z][10]))
                    A[z][c].set(w);
    }
    bool changed = true;
    while (changed) {
        changed = false;
        for (int i = 0; i < 10; i++)
            if (!live[id[i]])
                return false;
        for (int z = 0; z < n; z++)
            if (live[z]) {
                for (int i = 0; i < 10; i++)
                    if ((!A[z][Y[z][i]][id[i]] && (!single(Y[z], i) || !A[z][2][id[i]])) ||
                        (A[z][Y[z][i]] & opts[i] & live).none() ||
                        (single(Y[z], i) && (A[z][2] & opts[i] & live).none())) {
                        live.reset(z);
                        changed = true;
                        break;
                    }
            }
        for (int z = 0; z < n; z++)
            if (live[z])
                for (int c : {1, 3}) {
                    B can = A[z][c] & live;
                    for (int w = can._Find_first(); w < n; w = can._Find_next(w)) {
                        for (auto [a, b] : need[c])
                            if ((A[z][a] & A[w][b] & live).none()) {
                                A[z][c].reset(w);
                                A[w][c + 1].reset(z);
                                changed = true;
                                break;
                            }
                    }
                }
    }
    for (int z = 0; z < n; z++)
        if (live[z])
            for (int c = 1; c <= 4; c++) {
                B can = A[z][c] & live;
                for (int w = can._Find_first(); w < n; w = can._Find_next(w))
                    image[pos[z]][pos[w]] |= 1 << c;
            }
    return true;
}
int dom(P x, int i, int k) {
    if (x[i] < 3 && x[k] < 3)
        return 24;
    if (x[i] < 3)
        return single(x, i) ? 16 : 16 | (1 << (3 - x[i]));
    if (x[k] < 3)
        return single(x, k) ? 8 : 8 | (1 << (3 - x[k]));
    return 6;
}
// Enumerate the return marks on all ten generic rows.
bool test(V &Y, int i, int k, int t = 0) {
    if (t == 10) {
        V Z;
        int B = 1 << i, D = 1 << k;
        for (int j = 0; j < 5; j++)
            if (G[j][10] == 3)
                B |= 1 << j;
        for (int j = 5; j < 10; j++)
            if (G[j][10] == 4)
                D |= 1 << j;
        for (P x : Y)
            for (int m = dom(x, i, k); m; m &= m - 1) {
                int c = x[10] = __builtin_ctz(m);
                bool ok = true;
                for (int j = 0; j < 10; j++) {
                    if (x[j] >= 3 && ((c == 4 && (B >> j & 1)) || (c == 3 && (D >> j & 1))))
                        ok = false;
                    if (!T(x[j], G[j][10], c) && (!single(x, j) || !T(2, G[j][10], c)))
                        ok = false;
                }
                if (ok)
                    Z.push_back(x);
            }
        return sat(Z);
    }
    bool pass = false;
    for (int m = dom(G[t], i, k); m; m &= m - 1) {
        int c = G[t][10] = __builtin_ctz(m);
        bool ok = true;
        for (int j = 0; j < t; j++) {
            if (!T(G[t][j], G[j][10], c) && (!single(G[t], j) || !T(2, G[j][10], c)))
                ok = false;
            if (!T(G[j][t], c, G[j][10]) && (!single(G[j], t) || !T(2, c, G[j][10])))
                ok = false;
        }
        if (ok && test(Y, i, k, t + 1))
            pass = true;
    }
    return pass;
}
int rev(int c) { return c <= 2 ? 3 - c : 7 - c; }
// Condition on one ordinary point z. Index 0 is this point.
// Every generic profile is fixed modulo singleton signs. If z
// hits only i, both signs give generic copies with the same profile.
bool anchor(const V &Y, int z) {
    using BB = bitset<512>;
    int p[512], c[512], n = 1;
    p[0] = z;
    c[0] = 0;
    for (int w = 0; w < Y.size(); w++)
        for (int d = 1; d <= 4; d++)
            if (base[w][z] >> d & 1) {
                assert(n < 512);
                p[n] = w;
                c[n] = d;
                n++;
            }
    BB D[512][5], live, opts[10];
    P x = Y[z];
    for (int w = 0; w < n; w++) {
        live.set(w);
        if (w)
            for (int i = 0; i < 10; i++)
                if (equal(Y[p[w]].begin(), Y[p[w]].begin() + 10, G[i].begin()) &&
                    (rev(c[w]) == x[i] || (rev(c[w]) == 2 && single(x, i))))
                    opts[i].set(w);
        for (int v = 0; v < n; v++)
            for (int d = 1; d <= 4; d++)
                if (base[p[w]][p[v]] >> d & 1) {
                    if ((!w && !v) || (!w && d != rev(c[v])) || (!v && d != c[w]) ||
                        (w && v && !T(d, c[v], c[w])))
                        continue;
                    D[w][d].set(v);
                }
    }
    bool ch = true;
    while (ch) {
        ch = false;
        if (!live[0])
            return false;
        for (int i = 0; i < 10; i++)
            if ((opts[i] & ~live).any() || opts[i].count() != 1 + single(x, i))
                return false;
        for (int w = 0; w < n; w++)
            if (live[w])
                for (int i = 0; i < 10; i++) {
                    int d = Y[p[w]][i];
                    if (single(Y[p[w]], i)) {
                        if ((D[w][1] & opts[i]).any() && (D[w][2] & opts[i]).any())
                            continue;
                    } else if ((opts[i] & ~D[w][d]).none())
                        continue;
                    live.reset(w);
                    ch = true;
                    break;
                }
        for (int w = 0; w < n; w++)
            if (live[w])
                for (int d : {1, 3}) {
                    BB can = D[w][d] & live;
                    for (int v = can._Find_first(); v < n; v = can._Find_next(v)) {
                        for (auto [a, b] : need[d])
                            if ((D[w][a] & D[v][b] & live).none()) {
                                D[w][d].reset(v);
                                D[v][d + 1].reset(w);
                                ch = true;
                                break;
                            }
                    }
                }
    }
    for (int w = 0; w < n; w++)
        if (live[w])
            image[p[w]][z] |= 1 << c[w];
    return true;
}
bool check(V &Y, bool useAnchor) {
    indexP.clear();
    assert(Y.size() <= 200);
    memset(base, 0, sizeof(base));
    for (int z = 0; z < Y.size(); z++) {
        indexP[Y[z]] = z;
        for (int w = 0; w < Y.size(); w++)
            for (int c = 1; c <= 4; c++)
                if (edge(Y[z], Y[w], c))
                    base[z][w] |= 1 << c;
    }
    bool change = true;
    while (change) {
        change = false;
        if (useAnchor) {
            memset(image, 0, sizeof(image));
            for (int z = 0; z < Y.size(); z++)
                anchor(Y, z);
            for (int z = 0; z < Y.size(); z++)
                for (int w = 0; w < Y.size(); w++)
                    if (base[z][w] & ~image[z][w]) {
                        base[z][w] &= image[z][w];
                        change = true;
                        for (int c = 1; c <= 4; c++)
                            if (!(base[z][w] >> c & 1))
                                base[w][z] &= ~(1 << rev(c));
                    }
        }
        for (int i = 0; i < 5; i++)
            for (int k = 5; k < 10; k++)
                if (G[i][k] < 3) {
                    memset(image, 0, sizeof(image));
                    if (!test(Y, i, k))
                        return false;
                    for (int z = 0; z < Y.size(); z++)
                        for (int w = 0; w < Y.size(); w++)
                            if (base[z][w] & ~image[z][w]) {
                                base[z][w] &= image[z][w];
                                change = true;
                            }
                }
    }
    return true;
}
int main() {
    for (int c = 1; c <= 4; c++)
        for (int a = 1; a <= 4; a++)
            for (int b = 1; b <= 4; b++)
                if (T(c, b, a))
                    need[c].push_back({a, b});
    int id = 0;
    string s;
    while (cin >> s) {
        for (int i = 0; i < 10; i++) {
            if (i)
                cin >> s;
            for (int j = 0; j < 10; j++)
                G[i][j] = s[j] - '0';
            for (int j = 0; j < 10; j++)
                assert(!single(G[i], j) || G[i][j] == 1);
        }
        V Y;
        for (int m = 0; m < 625; m++) {
            int t = m;
            P x{};
            for (int b : {0, 5}) {
                for (int k = 0; k < 5; k++)
                    x[b + k] = b == 0 ? 3 : 4;
                int p = t % 5, q = t / 5 % 5;
                t /= 25;
                x[b + p] = 1;
                if (p != q)
                    x[b + q] = 2;
            }
            bool ok = true;
            for (int j = 0; j < 10; j++)
                if (!edge(x, G[j], x[j]) || (single(x, j) && !edge(x, G[j], 2)))
                    ok = false;
            if (ok)
                Y.push_back(x);
        }
        bool useAnchor = check(Y, false);
        cout << id++ << " " << useAnchor << " " << (useAnchor && check(Y, true)) << endl;
    }
}
