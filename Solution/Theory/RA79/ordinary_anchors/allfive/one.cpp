#include <bits/stdc++.h>
using namespace std;
constexpr int N = 5;
using P = array<int, 7>;
using L = vector<P>;
bool T(int c, int b, int a) {
    if (max({a, b, c}) <= 2)
        return c == b && a != c;
    if (min({a, b, c}) >= 3)
        return c != b || c == a;
    return true;
}
int hits(P x) { return N - count(x.begin(), x.begin() + N, 3); }
bool edge(P x, P y, int c) {
    if (c > 2)
        return true;
    for (int i = 0; i < N; i++)
        if (x[i] <= 2 && y[i] <= 2)
            if (hits(x) == 1 || hits(y) == 1 || !T(c, y[i], x[i]))
                return false;
    return true;
}
// Possible return labels. The high end is complete, the low end
// consists of only one test column, so low singleton status is unknown.
int opt(P x, int i, int d) {
    if (x[i] != 3 && x[N] != 4)
        return (x[i] == d && x[N] == 3 - d) ? 24 : 0;
    if (x[i] != 3)
        return hits(x) == 1 ? 16 : 16 | (1 << (3 - x[i]));
    if (x[N] != 4)
        return 8 | (1 << (3 - x[N]));
    return 6;
}
int bs(P x) {
    int m = 0;
    for (int j = 0; j < N; j++)
        if (x[j] < 3)
            m |= 1 << j;
    return m;
}

int accept[6][90];
using B = bitset<192>;
vector<pair<int, int>> need[5];
L Z;
B image;
// Test generic requests on profiles carrying both added columns.
// The generic row of W must have a blue self-label.
bool quick(L &G, int i, int d, int target) {
    int n = 0;
    P R[192];
    int idx[192];
    B D[7][5], id[7];
    for (int j = 0; j < Z.size(); j++) {
        P y = Z[j];
        for (int m = opt(y, i, d); m; m &= m - 1) {
            int c = __builtin_ctz(m);
            if (c == 4 && (target & ~bs(y)))
                continue;
            bool ok = true;
            for (int h = 0; h <= N; h++)
                if (!T(y[h], G[h][N + 1], c))
                    ok = false;
            if (!ok)
                continue;
            y[N + 1] = c;
            idx[n] = j;
            R[n++] = y;
        }
    }
    assert(n < 192);
    bool three = false, four = false;
    for (int z = 0; z < n; z++) {
        if (R[z][N + 1] == 3)
            three = true;
        if (R[z][N + 1] == 4)
            four = true;
        for (int h = 0; h <= N; h++) {
            P g = G[h];
            if (g == R[z])
                id[h].set(z);
            for (int c = 1; c <= 4; c++)
                if ((accept[h][idx[z]] >> c & 1) && T(c, R[z][N + 1], g[N + 1]))
                    D[h][c].set(z);
        }
    }
    if (!three || !four)
        return false;
    for (int h = 0; h <= N; h++)
        if (id[h].none())
            return false;
    for (int h = 0; h <= N; h++)
        for (int l = 0; l <= N; l++) {
            int c = G[h][l];
            for (auto [a, b] : need[c])
                if ((D[h][a] & D[l][b]).none())
                    return false;
        }
    bool w = false;
    for (int z = 0; z < n; z++)
        if (R[z][N + 1] > 2) {
            bool ok = true;
            for (int h = 0; h <= N; h++)
                if (!D[h][G[h][N + 1]][z])
                    ok = false;
            if (ok) {
                w = true;
                break;
            }
        }
    if (!w)
        return false;
    for (int z = 0; z < n; z++)
        image.set(idx[z]);
    return true;
}
bool doCheck = false;
// B includes i and the high generic rows marked 3.
// Every point marked 4 must hit all of B.
bool ret(L &G, int i, int d, int t = 0, int B = 0) {
    if (!t)
        B = 1 << i;
    if (__builtin_popcount(B) > 2)
        return false;
    if (t == N + 1) {
        for (P g : G)
            if (g[N + 1] == 4 && (B & ~bs(g)))
                return false;
        return !doCheck || quick(G, i, d, B);
    }
    bool answer = false;
    P &g = G[t];
    for (int m = opt(g, i, d); m; m &= m - 1) {
        int c = __builtin_ctz(m);
        g[N + 1] = c;
        bool ok = true;
        for (int j = 0; j < t; j++)
            if (!T(g[j], G[j][N + 1], c) || !T(G[j][t], c, G[j][N + 1]))
                ok = false;
        if (ok && ret(G, i, d, t + 1, B | (c == 3 && t < N ? 1 << t : 0))) {
            if (!doCheck)
                return true;
            answer = true;
        }
    }
    return answer;
}
int main(int argc, char **argv) {
    bool full = argc > 1;
    for (int c = 1; c <= 4; c++)
        for (int a = 1; a <= 4; a++)
            for (int b = 1; b <= 4; b++)
                if (T(c, b, a))
                    need[c].push_back({a, b});
    string line;
    int j = 0;
    while (getline(cin, line)) {
        L G(N), Y;
        int r = 0;
        for (char c : line)
            if (isdigit(c)) {
                G[r / N][r % N] = c == '0' ? 3 : c - '0';
                r++;
            }
        for (int z = 0; z < 243; z++) {
            P x{};
            int t = z;
            for (int i = 0; i < N; i++) {
                x[i] = t % 3 + 1;
                t /= 3;
            }
            if (!hits(x) || count(x.begin(), x.end(), 1) > 1 || count(x.begin(), x.end(), 2) > 1)
                continue;
            bool ok = true;
            for (int i = 0; i < N; i++)
                if (!edge(x, G[i], x[i]))
                    ok = false;
            if (ok)
                Y.push_back(x);
        }
        int rows = 0;
        assert(r == 25);
        for (P y : Y) {
            y[N] = 4;
            G.push_back(y);
            for (int z = 0; z < 243; z++) {
                int m = 0, h = z;
                for (int i = 0; i < N; i++) {
                    int a = h % 3 + 1;
                    h /= 3;
                    G[i][N] = a == 3 ? 4 : a;
                    if (a < 3)
                        m |= 1 << i;
                }
                if (__builtin_popcount(m) > 4)
                    continue;
                bool ok = true;
                for (int a = 0; a <= N; a++)
                    for (int b = 0; b <= N; b++)
                        if (!T(G[a][b], G[b][N], G[a][N]))
                            ok = false;
                if (!ok)
                    continue;

                doCheck = false;
                for (int i = 0; i < N && ok; i++)
                    for (int d = 1; d <= 2; d++)
                        if (G[i][N] == d || y[i] == 3 - d) {
                            if (!ret(G, i, d))
                                ok = false;
                        }
                if (!ok)
                    continue;
                if (!full) {
                    rows |= m;
                    continue;
                }
                doCheck = true;
                Z.clear();
                for (auto x : Y)
                    for (int a : {1, 2, 4})
                        if (edge(x, y, a)) {
                            x[N] = a;
                            bool ok = true;
                            for (int i = 0; i < N; i++)
                                if (!T(x[i], G[i][N], x[N]))
                                    ok = false;
                            if (ok)
                                Z.push_back(x);
                        }
                for (int i = 0; i < N && ok; i++)
                    for (int d = 1; d <= 2; d++)
                        if (G[i][N] == d || y[i] == 3 - d) {
                            for (int l = 0; l <= N; l++)
                                for (int z = 0; z < Z.size(); z++) {
                                    accept[l][z] = 0;
                                    for (int c = 1; c <= 4; c++)
                                        if (edge(G[l], Z[z], c) && T(c, Z[z][N], G[l][N]))
                                            accept[l][z] |= 1 << c;
                                }
                            image.reset();
                            if (!ret(G, i, d)) {
                                ok = false;
                                break;
                            }
                            L remaining;
                            for (int j = 0; j < Z.size(); j++)
                                if (image[j])
                                    remaining.push_back(Z[j]);
                            Z.swap(remaining);
                        }
                if (!ok)
                    continue;
                cout << "low ";
                for (int j = 0; j < N; j++)
                    cout << G[j][N];
                cout << " ";
                for (int j = 0; j < N; j++)
                    cout << y[j];
                for (P x : Z) {
                    cout << " ";
                    for (int j = 0; j <= N; j++)
                        cout << x[j];
                }
                cout << "\n";
                rows |= m;
            }
            G.pop_back();
        }
        cout << "end " << j++ << " " << rows << endl;
    }
}
