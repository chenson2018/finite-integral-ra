// Released under Apache 2.0 license as described in the file LICENSE.
//
// Incompatible blue edges for 79_83. Compile with g++ -std=c++17 -O3.
#include <algorithm>
#include <cassert>
#include <climits>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
const int N = 5;
using M = uint32_t;
// Diversity labels 1,2,3,4 are encoded by 0,1,2,3. Identity is 4.
// Profile f stores X-to-Y with X sampled second in its low bits,
// X sampled first in its high bits. Profile 16 is constant identity.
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
// The three diagonal types are forward blue, reverse blue, and principal.
int diag(int i) { return i ? i == 1 ? 14 : 16 : 11; }
// An option mask uses bit f for a profile. A label mask uses bit a.
// A demand mask uses bit (4*a+b) for the labels from both ends to a witness.
M opt[17][17], sides[3][3], ext[17][17], need[32], pack[32][32], poss[17], strict[17];
void prepare() {
    for (int f = 0; f <= 16; f++)
        for (int g = 0; g <= 16; g++) {
            // For an external point and two coupled points, test both
            // orders placing the external point first or last.
            for (int a = 0; a < 4; a++)
                if (T(lab(f, 0), a, lab(g, 0)) && T(lab(f, 1), a, lab(g, 1)))
                    ext[f][g] |= 1 << a;
            // Compatibility on X,Y,Z in all six sampling orders.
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
        // Without an infinite clique, only red can be added.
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
// Row stores diagonal type, profiles from anchors, and upper
// bounds on the coupled diversity masks, including the diagonal.
struct Row {
    int o;
    int t[N];
    M u[N + 1];
};
// K is a lower bound on coupled diversity masks for the anchors.
struct Frame {
    int n;
    int F[N][N];
    M K[N][N];
    vector<Row> rows;
    M options(const Row &d, const Row &e) {
        M opts = sides[d.o][e.o];
        for (int k = 0; k < n && opts; k++)
            opts &= opt[d.t[k]][e.t[k]];
        return opts;
    }
    // Filter the compulsory anchor couplings against d. Then compute
    // the initial upper bounds for d using every available external point.
    bool add(Row d) {
        for (int i = 0; i < n; i++)
            for (int j = i; j < n; j++)
                if (K[i][j] & ~ext[flipf(d.t[i])][flipf(d.t[j])])
                    return false;
        for (int i = 0; i <= n; i++) {
            int f = i == n ? diag(d.o) : d.t[i];
            d.u[i] = poss[f];
            for (int k = 0; k < n; k++)
                d.u[i] &= ext[i == n ? d.t[k] : F[k][i]][d.t[k]];
            d.u[i] &= ext[flipf(f)][diag(d.o)];
        }
        rows.push_back(d);
        return true;
    }
    // Test all demands on compulsory anchor labels and possible
    // labels incident with d. A surviving row can lose optional labels.
    bool supported(Row &d) {
        M left[N + 1][N + 1] = {};
        int count = 0;
        for (int i = 0; i <= n; i++)
            for (int j = i; j <= n; j++) {
                left[i][j] = need[j < n ? K[i][j] : d.u[i]];
                if (left[i][j])
                    count++;
            }
        for (auto &e : rows) {
            M m = options(d, e);
            while (m) {
                int w = __builtin_ctz(m);
                m &= m - 1;
                // Upper bounds on labels to witness e when d is also present.
                M u[N + 1];
                u[n] = poss[w] & ext[diag(d.o)][w] & ext[flipf(w)][diag(e.o)];
                for (int i = 0; i < n; i++) {
                    u[n] &= ext[d.t[i]][e.t[i]];
                    u[i] = e.u[i] & ext[flipf(d.t[i])][w];
                }
                for (int i = 0; i <= n; i++)
                    for (int j = i; j <= n; j++)
                        if (left[i][j] && !(left[i][j] &= ~pack[u[i]][u[j]]))
                            count--;
                if (!count)
                    return true;
            }
        }
        // An uncovered demand forbids each label that requires it.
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
    // Add any new compulsory coupled labels in k.
    void edge(int i, int j, int f, M k = 0) {
        F[i][j] = f;
        F[j][i] = flipf(f);
        K[i][j] = strict[f] | k;
        K[j][i] = strict[flipf(f)] | ((k & 5) << 1) | ((k & 10) >> 1);
    }
};
// Choose one compulsory demand and promote every possible witness.
// If five anchors do not suffice, report failure of the verification.
bool reject(Frame &A) {
    if (!A.prune())
        return true;
    int n = A.n, count = INT_MAX, ii = -1, jj = -1, bb = -1;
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
                    // The choice of demand is only a search heuristic.
                    int num = 0;
                    for (auto &d : A.rows)
                        if (pack[d.u[i]][d.u[j]] >> b & 1)
                            num++;
                    if (num < count) {
                        count = num;
                        ii = i;
                        jj = j;
                        bb = b;
                    }
                }
    cout << "n " << n << " size " << A.rows.size() << " best " << ii << "," << jj << "," << bb
         << " count " << count << endl;
    if (!count)
        return true;
    if (ii < 0 || n == N)
        return false;
    for (auto &d : A.rows)
        if (pack[d.u[ii]][d.u[jj]] >> bb & 1) {
            Frame B = A;
            B.rows.clear();
            B.n = n + 1;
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
            if (!reject(B))
                return false;
        }
    return true;
}
int main() {
    prepare();
    for (int f : {0, 1}) {
        Frame A{};
        A.n = 2;
        A.edge(0, 0, 11);
        A.edge(1, 1, 14);
        A.edge(0, 1, f);
        for (int k = 0; k < 3; k++)
            for (int h = 0; h <= 16; h++)
                if ((sides[0][k] >> h & 1) && lab(h, 0) != 2)
                    for (int g = 0; g <= 16; g++)
                        if ((sides[1][k] >> g & 1) && (opt[f][h] >> g & 1) && lab(g, 0) != 3)
                            A.add({k, {h, g}, {}});
        cout << "Initial mixed profile " << f << endl;
        if (!reject(A)) {
            cerr << "Verification failed" << endl;
            return 1;
        }
    }
    cout << "Both mixed profiles rejected" << endl;
}
