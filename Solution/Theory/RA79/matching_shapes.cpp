// Released under Apache 2.0 license as described in the file LICENSE.
//
// Extra sampling between the two endpoints of a demand in 79_83.
// See MatchingShapes.md for the proof, notation and preservation invariant.
#include <algorithm>
#include <cassert>
#include <climits>
#include <cstdint>
#include <iostream>
#include <vector>

using namespace std;
const int N = 6;
using M = uint32_t;
// Labels 0..3 are red, reverse red, blue, reverse blue. Identity is 4.
// Profile 16 is constant identity. Otherwise bit pair p is the label
// from the left endpoint to the right, with the left sampled first if p=1.
int lab(int f, int p) { return f == 16 ? 4 : (f >> (2 * p)) & 3; }
int rv(int c) { return c == 4 ? 4 : c ^ 1; }
int flipf(int f) { return f == 16 ? f : rv(lab(f, 0)) * 4 + rv(lab(f, 1)); }
bool T(int c, int b, int a) {
    if (c == 4 || a == 4 || b == 4)
        return c == 4 ? a == b : a == 4 ? rv(c) == b : c == a;
    if (max({c, b, a}) < 2)
        return c == b && a != c;
    if (min({c, b, a}) >= 2)
        return c != b || a == c;
    return true;
}
int diag(int i) { return i ? i == 1 ? 14 : 16 : 11; }
// G[mask][a] gives labels b passing every edge in mask with legs a,b.
M G[32][5], tri[5][5];

M eqadd(int f) { return (f == 16 || f == 11 || f == 14) ? 16 : 0; }
M opt[17][17], sides[3][3], ext[17][17], need[32], pack[32][32], poss[17], strict[17];
void prepare() {
    for (int u = 0; u < 32; u++)
        for (int a = 0; a < 5; a++)
            for (int b = 0; b < 5; b++) {
                bool ok = true;
                for (int c = 0; c < 5; c++)
                    if (u >> c & 1)
                        ok &= T(c, b, a);
                if (ok)
                    G[u][a] |= 1 << b;
                if (u < 5 && T(u, b, a))
                    tri[u][a] |= 1 << b;
            }

    for (int f = 0; f <= 16; f++)
        for (int g = 0; g <= 16; g++) {
            for (int a = 0; a < 4; a++)
                if (T(lab(f, 0), a, lab(g, 0)) && T(lab(f, 1), a, lab(g, 1)))
                    ext[f][g] |= 1 << a;
            for (int h = 0; h <= 16; h++) {
                bool ok = true;
                for (int p = 0; p < 2; p++)
                    for (int q = 0; q < 2; q++)
                        for (int r = 0; r < 2; r++)
                            if (p != q || p == r)
                                ok &= T(lab(f, p), lab(h, q), lab(g, r));
                if (ok)
                    opt[f][g] |= 1 << h;
            }
        }
    for (int f = 0; f <= 16; f++) {
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
                if ((opt[diag(i)][f] >> f & 1) && (opt[f][f] >> diag(j) & 1))
                    sides[i][j] |= 1 << f;
        strict[f] = ((1 << lab(f, 0)) | (1 << lab(f, 1))) & 15;
        poss[f] = strict[f] | (f == 16 ? 0 : 3);
    }
    for (int s = 0; s < 16; s++)
        for (int r = 0; r < 16; r++)
            for (int a = 0; a < 4; a++)
                for (int b = 0; b < 4; b++) {
                    if ((s >> a & 1) && (r >> b & 1))
                        pack[s][r] |= 1 << (4 * a + b);
                    for (int c = 0; c < 4; c++)
                        if ((s >> c & 1) && T(c, b, a))
                            need[s] |= 1 << (4 * a + b);
                }
}
M extras(int f, int i, int j) {
    // Extra blue only with equal chain directions and red entries.
    return (i == j && i < 2 && (f == 0 || f == 1 || f == 4 || f == 5)) ? 12 : 0;
}
struct Row {
    int o;
    int t[N];
    M u[N + 1];
};
// A single middle value for each position, including the endpoints.
// Here n is the last index, while in Frame it is the number of anchors.
struct Mid {
    int n;
    int F[N + 1][N + 1], K[N + 1][N + 1];
    M m[N + 1], allow[N + 1];
    bool solve(int k) {
        assert(n < N);
        if (k > n)
            return true;
        M bits = m[k];
        while (bits) {
            int b = __builtin_ctz(bits);
            bits &= bits - 1;
            bool ok = true;
            M old[N + 1];
            for (int l = k + 1; l <= n; l++) {
                old[l] = m[l];
                m[l] &= G[K[k][l]][b];
                ok &= !!m[l];
            }
            if (ok && solve(k + 1))
                return true;
            for (int l = k + 1; l <= n; l++)
                m[l] = old[l];
        }
        return false;
    }
    bool mid(int i, int j, int a, int b) {
        for (int k = 0; k <= n; k++) {
            int p = lab(F[i][k], 1), q = lab(F[j][k], 0);
            m[k] = allow[k] & tri[p][a] & tri[q][b];
            if (!m[k])
                return false;
        }
        return solve(0);
    }
    M pass(int i, int j, M bs) {
        M valid = 0;
        while (bs) {
            int b = __builtin_ctz(bs);
            bs &= bs - 1;
            if (mid(i, j, b >> 2, b & 3))
                valid |= 1 << b;
        }
        return valid;
    }
};
struct Frame {
    int n, o[N];
    int F[N][N];
    M K[N][N];
    vector<Row> rows;
    int extra;
    M options(const Row &d, const Row &e) {
        M opts = sides[d.o][e.o];
        for (int k = 0; k < n && opts; k++)
            opts &= opt[d.t[k]][e.t[k]];
        return opts;
    }
    bool add(Row d) {
        for (int i = 0; i < n; i++)
            for (int j = i; j < n; j++)
                if (K[i][j] & ~ext[flipf(d.t[i])][flipf(d.t[j])])
                    return false;
        for (int i = 0; i <= n; i++) {
            int f = i == n ? diag(d.o) : d.t[i];
            d.u[i] = poss[f] | extras(f, i == n ? d.o : o[i], d.o);
            for (int k = 0; k < n; k++)
                d.u[i] &= ext[i == n ? d.t[k] : F[k][i]][d.t[k]];
            d.u[i] &= ext[flipf(f)][diag(d.o)];
        }
        if (extra && lab(d.t[2], 0) == extra)
            return false;
        rows.push_back(d);
        return true;
    }
    // Each row must allow all compulsory demands. Additional labels
    // incident to this row are removed if any of their demands fail.
    bool supported(Row &d) {
        Mid h{};
        h.n = n;
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) {
                h.F[i][j] = F[i][j];
                h.K[i][j] = K[i][j];
            }
            h.F[i][n] = d.t[i];
            h.F[n][i] = flipf(d.t[i]);
            h.K[i][n] = strict[d.t[i]];
        }
        h.F[n][n] = diag(d.o);
        M p[N + 1][N + 1] = {};

        M left[N + 1][N + 1] = {};
        int count = 0;
        for (int i = 0; i <= n; i++)
            for (int j = i; j <= n; j++) {
                left[i][j] = need[j < n ? K[i][j] : d.u[i]];
                if (left[i][j])
                    count++;
                p[i][j] = need[1 << lab(h.F[i][j], 1)];
                p[j][i] = need[1 << lab(h.F[j][i], 1)];
                count += !!p[i][j] + (i != j && !!p[j][i]);
            }
        for (auto &e : rows) {
            M m = options(d, e);
            while (m) {
                int w = __builtin_ctz(m);
                m &= m - 1;
                M u[N + 1];
                u[n] =
                    (poss[w] | extras(w, d.o, e.o)) & ext[diag(d.o)][w] & ext[flipf(w)][diag(e.o)];
                for (int i = 0; i < n; i++) {
                    u[n] &= ext[d.t[i]][e.t[i]];
                    u[i] = e.u[i] & ext[flipf(d.t[i])][w];
                }
                for (int i = 0; i <= n; i++)
                    for (int j = i; j <= n; j++)
                        if (left[i][j] && !(left[i][j] &= ~pack[u[i]][u[j]]))
                            count--;
                for (int i = 0; i <= n; i++)
                    h.allow[i] = u[i] | eqadd(i < n ? e.t[i] : w);
                for (int i = 0; i <= n; i++)
                    for (int j = 0; j <= n; j++)
                        if (p[i][j] && !(p[i][j] &= ~h.pass(i, j, p[i][j] & pack[u[i]][u[j]])))
                            count--;
                if (!count)
                    return true;
            }
        }
        for (int i = 0; i <= n; i++)
            for (int j = 0; j <= n; j++)
                if (p[i][j])
                    return false;
        for (int i = 0; i < n; i++)
            for (int j = i; j < n; j++)
                if (left[i][j])
                    return false;
        for (int i = 0; i <= n; i++) {
            for (int a = 0; a < 4; a++)
                if ((d.u[i] >> a & 1) && (left[i][n] & need[1 << a]))
                    d.u[i] &= ~(1 << a);
            if (strict[i == n ? diag(d.o) : d.t[i]] & ~d.u[i])
                return false;
        }
        return true;
    }
    bool prune() {
        while (true) {
            vector<Row> keep;
            bool changed = false;
            for (auto d : rows) {
                Row old = d;
                if (supported(d)) {
                    keep.push_back(d);
                    for (int k = 0; k <= n; k++)
                        if (d.u[k] != old.u[k])
                            changed = true;
                }
            }
            if (keep.size() == rows.size() && !changed)
                break;
            rows.swap(keep);
        }
        return !rows.empty();
    }
    void edge(int i, int j, int f, M k = 0) {
        F[i][j] = f;
        F[j][i] = flipf(f);
        K[i][j] = strict[f] | k;
        K[j][i] = strict[flipf(f)] | ((k & 5) << 1) | ((k & 10) >> 1);
    }
};
// Promote a witness row, trying every profile consistent with the
// demand. Failure to close a branch at the depth limit fails the check.
bool reject(Frame &A, int depth) {
    if (!A.prune())
        return true;
    int n = A.n, count = INT_MAX, ii = -1, jj = -1, bb = -1, mm = 0;
    Mid h{};
    h.n = n - 1;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) {
            h.F[i][j] = A.F[i][j];
            h.K[i][j] = A.K[i][j];
        }
    auto ok = [&](Row &d, int i, int j, int b, int m) {
        if (!(pack[d.u[i]][d.u[j]] >> b & 1))
            return false;
        for (int k = 0; k < n; k++)
            h.allow[k] = d.u[k] | eqadd(d.t[k]);
        return !m || h.mid(i, j, b >> 2, b & 3);
    };
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            for (int b = 0; b < 16; b++)
                if (need[1 << lab(A.F[i][j], 1)] >> b & 1) {
                    bool seen = false;
                    for (int k = 0; k < n; k++)
                        if (pack[A.K[i][k]][A.K[j][k]] >> b & 1)
                            seen = true;
                    if (seen)
                        continue;
                    int num = 0;
                    for (auto &d : A.rows)
                        if (ok(d, i, j, b, 1))
                            num++;
                    if (num < count) {
                        count = num;
                        ii = i;
                        jj = j;
                        bb = b;
                        mm = 1;
                    }
                }

    for (int i = 0; i < n; i++)
        for (int j = i; j < n; j++)
            for (int b = 0; b < 16; b++)
                if ((need[A.K[i][j]] >> b) & 1) {
                    bool seen = false;
                    for (int k = 0; k < n; k++)
                        if (pack[A.K[i][k]][A.K[j][k]] >> b & 1)
                            seen = true;
                    if (seen)
                        continue;
                    int num = 0;
                    for (auto &d : A.rows)
                        if (pack[d.u[i]][d.u[j]] >> b & 1)
                            num++;
                    if (num < count) {
                        count = num;
                        ii = i;
                        jj = j;
                        bb = b;
                        mm = 0;
                    }
                }
    cout << "n " << n << " size " << A.rows.size() << " best " << ii << "," << jj << "," << bb
         << " count " << count << endl;
    if (!count)
        return true;
    if (ii < 0 || !depth)
        return false;
    for (auto &d : A.rows)
        if (ok(d, ii, jj, bb, mm)) {
            Frame B = A;
            B.rows.clear();
            B.n = n + 1;
            B.o[n] = d.o;
            B.edge(n, n, diag(d.o));
            for (int k = 0; k < n; k++)
                B.edge(k, n, d.t[k], (k == ii ? 1 << (bb / 4) : 0) | (k == jj ? 1 << (bb % 4) : 0));
            for (auto e : A.rows) {
                M m = A.options(d, e);
                while (m) {
                    int w = __builtin_ctz(m);
                    m &= m - 1;
                    e.t[n] = w;
                    B.add(e);
                }
            }
            cout << " choose " << d.o;
            for (int k = 0; k < n; k++)
                cout << " " << d.t[k];
            cout << " rows " << B.rows.size() << endl;
            if (!reject(B, depth - 1))
                return false;
        }
    return true;
}
// Starting profile 3 gets an additional low ultrafilter, 12 an additional high.
bool other_contact(Frame &A, int f) {
    if (!A.prune())
        return true;
    int k = (f == 3 ? 0 : 1);
    for (auto &d : A.rows) {
        if (d.o != 1 - k)
            continue;
        int s = (k == 0 ? d.t[0] : flipf(d.t[1]));
        if (s != 7 && s != 13)
            continue;
        if (lab(d.t[1 - k], 1) == 2 + k)
            continue;
        Frame B = A;
        B.rows.clear();
        B.n = 3;
        B.o[2] = d.o;
        B.extra = 3 - k;
        B.edge(2, 2, diag(d.o));
        for (int i = 0; i < 2; i++)
            B.edge(i, 2, d.t[i]);
        for (auto e : A.rows) {
            M m = A.options(d, e);
            while (m) {
                int w = __builtin_ctz(m);
                m &= m - 1;
                e.t[2] = w;
                B.add(e);
            }
        }
        cout << " contact " << d.o << " " << d.t[0] << " " << d.t[1] << " rows " << B.rows.size()
             << endl;
        if (!reject(B, 2))
            return false;
    }
    return true;
}
int main() {
    prepare();
    for (int f : {0, 1, 4, 5, 7, 13, 15, 3, 12}) {
        Frame A{};
        A.n = 2;
        A.o[0] = 0;
        A.o[1] = 1;
        A.edge(0, 0, 11);
        A.edge(1, 1, 14);
        A.edge(0, 1, f, 1);
        for (int k = 0; k < 3; k++)
            for (int h = 0; h <= 16; h++)
                if ((sides[0][k] >> h & 1) && lab(h, 0) != 2)
                    for (int g = 0; g <= 16; g++)
                        if ((sides[1][k] >> g & 1) && (opt[f][h] >> g & 1) && lab(g, 0) != 3)
                            A.add({k, {h, g}, {}});
        cout << "Testing profile " << f << endl;
        if (!(f == 3 || f == 12 ? other_contact(A, f) : reject(A, 3))) {
            cout << "Undecided" << endl;
            return 1;
        }
        cout << "Rejected profile " << f << endl;
    }
}
