#include <bits/stdc++.h>
using namespace std;

// Reverse blue. L=5 is the original high end with blue digit 4,
// H=5 or 6 the opposite end with blue digit 3.
constexpr int cap = 1024;
using P = array<int, 13>;
using Profile = pair<P, int>; // current profile and index before adding W
using Table = vector<Profile>;
using Bits = bitset<cap>;
int L, H, K;
vector<P> extra[5];

P G[8];
int M[8], J[8]; // low rows hitting high i, and those hitting only i
vector<pair<int, int>> need[5];
Bits base[cap][5], image[cap][5];

int code(const P &x) {
    int r = 0;
    for (int j = 0; j < L; j++)
        r = r * 3 + (x[j] < 3 ? x[j] : 0);
    return r;
}
bool allowed[8][243], choice[8][243][5];
int mask(const P &x, int start, int end) {
    int a = 0;
    for (int k = start; k < end; k++)
        if (x[k] < 3)
            a |= 1 << (k - start);
    return a;
}
int lm(const P &x) { return mask(x, 0, L); }
int hm(const P &x) { return mask(x, L, K); }
bool single(int a) { return __builtin_popcount(a) == 1; }

bool triangle(int c, int b, int a) {
    if (max({a, b, c}) <= 2)
        return c == b && c != a;
    if (min({a, b, c}) >= 3)
        return c != b || c == a;
    return true;
}

bool edge(const P &x, const P &y, int c) {
    if (c > 2)
        return true;
    if ((lm(x) & lm(y)) && (single(lm(x)) || single(lm(y))))
        return false;
    if ((hm(x) & hm(y)) && (single(hm(x)) || single(hm(y))))
        return false;
    for (int k = 0; k < K; k++)
        if (!triangle(c, y[k], x[k]))
            return false;
    return true;
}

// possible[j] represents the chosen generic low row j.
// alt[j] allows alternative representatives of that low class.
// opt[i] allows all representatives of high class i.
// extra[j] restricts the first L alternative rows on the second pass.
template <int width> bool saturate(const Table &Y, bool withMark) {
    using B = bitset<width>;
    int n = Y.size();
    assert(n <= width);
    B D[width][5], live, alt[8], possible[8], opt[8];
    int id[8];
    for (int z = 0; z < n; z++) {
        auto [x, p] = Y[z];
        live.set(z);

        for (int w = 0; w < n; w++) {
            const auto &[y, q] = Y[w];
            for (int c = 1; c <= 4; c++)
                if (base[p][c][q] && (!withMark || triangle(c, y[K], x[K])))
                    D[z][c].set(w);
        }
        for (int j = 0; j < L; j++) {
            if (x[j] != 4)
                continue;
            if (extra[j].empty())
                alt[j].set(z);
            for (P y : extra[j])
                if (equal(x.begin(), x.begin() + K, y.begin()))
                    alt[j].set(z);
            if (x == G[j])
                possible[j].set(z);
        }
        for (int i = 0; i < H; i++)
            if (x[L + i] == 3 && allowed[i][code(x)])
                opt[i].set(z);
    }
    // In the last H positions a singleton is stored as 1 regardless of sign.
    auto available = [&](int z, int i) {
        const auto &x = Y[z].first;
        if (x[L + i] < 3 && single(hm(x)))
            return D[z][1] | D[z][2];
        return D[z][x[L + i]];
    };
    bool changed = true;
    while (changed) {
        changed = false;
        for (int j = 0; j < L; j++) {
            possible[j] &= live;
            if (possible[j].none())
                return false;
            {
                assert(possible[j].count() == 1);
                id[j] = possible[j]._Find_first();
                if (!D[id[j]][3][id[j]])
                    return false;
            }
        }
        for (int i = 0; i < H; i++) {
            opt[i] &= live;

            for (int j = 0; j < L; j++)
                opt[i] &= available(id[j], i);
            if (opt[i].none())
                return false;
        }
        for (int z = 0; z < n; z++) {
            if (!live[z])
                continue;
            const auto &x = Y[z].first;
            bool ok = true;
            for (int j = 0; j < L; j++) {
                if ((D[z][x[j]] & possible[j]).none())
                    ok = false;
                if (x[j] < 3 && single(lm(x)) && (D[z][3 - x[j]] & alt[j] & live).none())
                    ok = false;
            }
            for (int i = 0; i < H; i++) {
                if ((available(z, i) & opt[i]).none())
                    ok = false;
                if (x[L + i] < 3 && single(hm(x)) &&
                    ((D[z][1] & opt[i]).none() || (D[z][2] & opt[i]).none()))
                    ok = false;
            }

            if (!ok) {
                live.reset(z);
                changed = true;
            }
        }
        for (int z = 0; z < n; z++) {
            if (!live[z])
                continue;
            for (int c : {1, 3}) {
                B adj = D[z][c] & live;
                for (int w = adj._Find_first(); w < n; w = adj._Find_next(w)) {
                    for (auto [a, b] : need[c]) {
                        if ((D[z][a] & D[w][b] & live).none()) {
                            D[z][c].reset(w);
                            D[w][c + 1].reset(z);
                            changed = true;
                            break;
                        }
                    }
                }
            }
        }
    }
    for (int i = 0; i < K; i++) {
        for (int j = 0; j < i; j++) {
            if ((i < L) != (j < L))
                continue;
            bool found = false;
            for (int z = 0; z < n; z++)
                if (live[z] && (Y[z].first[i] < 3) != (Y[z].first[j] < 3))
                    found = true;
            if (!found)
                return false;
        }
    }
    for (int z = 0; z < n; z++) {
        if (!live[z])
            continue;
        for (int c = 1; c <= 4; c++) {
            B good = D[z][c] & live;
            for (int w = good._Find_first(); w < n; w = good._Find_next(w))
                image[Y[z].second][c].set(Y[w].second);
        }
    }
    return true;
}

bool sat(const Table &Y, bool withMark) {
    if (Y.size() <= 128)
        return saturate<128>(Y, withMark);
    if (Y.size() <= 256)
        return saturate<256>(Y, withMark);
    if (Y.size() <= 512)
        return saturate<512>(Y, withMark);
    return saturate<cap>(Y, withMark);
}

// A red mark where
// an endpoint is hit must have the sign opposite to the hit.
// targets are all low positions forced at any point with mark 3.
int domain(const P &x, int i, int k, int targets) {
    if (x[k] < 3 && x[L + i] < 3)
        return (targets & ~lm(x)) ? 16 : 24;
    if (x[k] < 3) {
        int a = (targets & ~lm(x)) ? 0 : 8;
        return single(lm(x)) ? a : a | (1 << (3 - x[k]));
    }
    if (x[L + i] < 3) {
        int a = 16;
        return single(hm(x)) ? a : a | (1 << (3 - x[L + i]));
    }
    return 6;
}

bool extend(const Table &Y, int i, int k, int t = 0, int targets = 0) {
    if (!t)
        targets = J[i] | (1 << k);
    if (__builtin_popcount(targets) > 2)
        return false;
    if (t == L) {
        Table Z;
        for (auto [x, p] : Y) {
            for (int m = domain(x, i, k, targets); m; m &= m - 1) {
                x[K] = __builtin_ctz(m);
                bool ok = true;

                for (int j = 0; j < L; j++)
                    if (!triangle(x[j], G[j][K], x[K]))
                        ok = false;
                if (ok)
                    Z.emplace_back(x, p);
            }
        }
        return sat(Z, true);
    }
    bool found = false;
    for (int m = domain(G[t], i, k, targets); m; m &= m - 1) {
        int c = __builtin_ctz(m);
        G[t][K] = c;
        bool ok = true;
        for (int j = 0; j < t; j++)
            if (!triangle(G[t][j], G[j][K], c) || !triangle(G[j][t], c, G[j][K]))
                ok = false;
        if (ok && extend(Y, i, k, t + 1, targets | (c == 4 ? 1 << t : 0)))
            found = true;
    }
    G[t][K] = 0;
    return found;
}

Table profiles() {
    Table Y;
    int total = 1;
    for (int j = 0; j < K; j++)
        total *= 3;
    for (int m = 0; m < total; m++) {
        P x{};
        int r = m;
        for (int j = 0; j < K; j++) {
            x[j] = r % 3 + 1;
            if (j < L && x[j] == 3)
                x[j] = 4;
            r /= 3;
        }
        if (!lm(x) || !hm(x))
            continue;
        bool ok = true;
        for (int c : {1, 2})
            if (count(x.begin(), x.begin() + L, c) > 1 ||
                count(x.begin() + L, x.begin() + K, c) > 1)
                ok = false;
        if (!ok || (single(hm(x)) && count(x.begin() + L, x.begin() + K, 2)))
            continue;
        for (int i = 0; i < H; i++) {
            int a = x[L + i];
            int p = code(x);
            if (a < 3 && single(hm(x))) {
                if (!choice[i][p][1] || !choice[i][p][2])
                    ok = false;
            } else if (!choice[i][p][a])
                ok = false;
        }

        for (int j = 0; j < L; j++)
            if (!edge(x, G[j], x[j]))
                ok = false;
        if (ok)
            Y.emplace_back(x, Y.size());
    }
    assert(Y.size() <= cap);
    return Y;
}

int test(const Table &Y) {
    for (int z = 0; z < int(Y.size()); z++) {
        for (int c = 1; c <= 4; c++) {
            base[z][c].reset();
            image[z][c].reset();
            for (int w = 0; w < int(Y.size()); w++)
                if (edge(Y[z].first, Y[w].first, c))
                    base[z][c].set(w);
        }
    }
    auto meet = [&]() {
        bool changed = false;
        for (int z = 0; z < int(Y.size()); z++) {
            for (int c = 1; c <= 4; c++) {
                if ((base[z][c] & ~image[z][c]).any())
                    changed = true;
                base[z][c] &= image[z][c];
                image[z][c].reset();
            }
        }
        return changed;
    };
    for (int r = 0; r < 4; r++) {
        if (!sat(Y, false))
            return 2 * r;
        bool changed = meet();
        for (int i = 0; i < H; i++) {
            for (int k = 0; k < L; k++) {
                if (!(M[i] >> k & 1))
                    continue;
                if (!extend(Y, i, k))
                    return 2 * r + 1;
                changed |= meet();
            }
        }
        if (!changed)
            break;
    }
    return 9;
}

int main() {
    for (int c = 1; c <= 4; c++)
        for (int a = 1; a <= 4; a++)
            for (int b = 1; b <= 4; b++)
                if (triangle(c, b, a))
                    need[c].emplace_back(a, b);
    // The first five columns are the original high end. Reverse blue here.
    int mode, size;
    while (cin >> mode >> size) {
        assert(size == 5 || size == 6);
        assert(mode == 1);
        L = 5;
        H = size;
        K = L + H;
        fill(M, M + H, 0);
        fill(J, J + H, 0);
        for (int j = 0; j < L; j++) {
            string row;
            cin >> row;
            assert(int(row.size()) == (K));
            G[j] = {};
            int count = 0;
            for (int z = 0; z < K; z++) {
                int c = row[z] - '0';
                assert(0 <= c && c <= 2);
                G[j][z] = c ? c : (z < L ? 4 : 3);
                if (z >= L && c) {
                    count++;
                    M[z - L] |= 1 << j;
                }
            }
            assert(count == 1 || count == 2);
            if (count == 1)
                for (int i = 0; i < H; i++)
                    if (G[j][L + i] < 3)
                        J[i] |= 1 << j;
        }

        memset(allowed, 0, sizeof(allowed));
        memset(choice, 0, sizeof(choice));
        for (int i = 0; i < H; i++) {
            int t;
            cin >> t;
            while (t--) {
                string b;
                int n;
                cin >> b >> n;
                P x{};
                for (int j = 0; j < L; j++)
                    x[j] = b[j] - '0';
                allowed[i][code(x)] = true;
                while (n--) {
                    string u;
                    cin >> u;
                    for (int j = 0; j < L; j++)
                        x[j] = u[j] - '0';
                    int d = u[5] - '0';
                    choice[i][code(x)][d == 4 ? 3 : d] = true;
                }
            }
        }
        for (int j = 0; j < 5; j++) {
            extra[j].clear();
            int n;
            cin >> n;
            while (n--) {
                string s;
                cin >> s;
                P y{};
                for (int t = 0; t < K; t++)
                    y[t] = t < 5 && s[t] == '3' ? 4 : s[t] - '0';
                extra[j].push_back(y);
            }
        }
        Table Y = profiles();
        int code = test(Y);
        cout << code << endl;
    }
}
