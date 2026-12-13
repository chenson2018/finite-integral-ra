// Released under Apache 2.0 license as described in the file LICENSE.
//
// Two free coordinates, arbitrary additional frozen comparisons.
// g++ -O3 -std=c++17 generic_orders.cpp -o generic_orders
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Mask = bitset<256>;
using Requirements = uint64_t;
// Coordinates of p are comparison bits. A one means the second point is higher.
// A table consists of four 2-bit labels, stored as 0,1,2,3 for labels 1,2,3,4.
int label(int f, int p) { return (f >> (2 * p)) & 3; }
bool up(int p, int i) { return ((p >> (i & 1)) & 1) != (i >> 1); }
int diag(int i) {
    int f = 0;
    for (int p = 0; p < 4; p++) f |= (up(p, i) ? 2 : 3) << (2 * p);
    return f;
}
bool triangle(int c, int b, int a) {
    if (c < 2 && b < 2 && a < 2) return c == b && c != a;
    if (c >= 2 && b >= 2 && a >= 2) return c != b || c == a;
    return true;
}
// The mask bit (p,a,b) asks for labels a,b from the two endpoints to a witness.
Requirements bit(int p, int a, int b) { return 1ULL << (16 * p + 4 * a + b); }
Requirements need[256], give[256][256][256];
Mask compat[256][256], sides[4][4];
void prepare() {
    for (int f = 0; f < 256; f++) {
        for (int p = 0; p < 4; p++)
            for (int a = 0; a < 4; a++)
                for (int b = 0; b < 4; b++)
                    if (triangle(label(f, p), b, a)) need[f] |= bit(p, a, b);
        // Tables f on X,Y, h on X,Z, g on Y,Z. If p and q agree on
        // a coordinate, r is forced on that coordinate.
        for (int h = 0; h < 256; h++)
            for (int g = 0; g < 256; g++) {
                Requirements possible = 0;
                for (int p = 0; p < 4; p++)
                    for (int q = 0; q < 4; q++)
                        for (int r = 0; r < 4; r++)
                            if (((p ^ r) & (q ^ r)) == 0)
                                possible |= bit(p, label(h, r), label(g, q));
                if ((possible & ~need[f]) == 0) {
                    compat[f][h].set(g);
                    give[f][h][g] = possible;
                }
            }
    }
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            for (int f = 0; f < 256; f++)
                if (compat[diag(i)][f][f] && compat[f][f][diag(j)]) sides[i][j].set(f);
}
bool high(int f) {
    for (int p = 0; p < 4; p++) {
        if (label(f, p) == 2 && !up(p, 0)) return false;
        if (label(f, p) < 2 && label(f, p | 1) == 3) return false;
    }
    return true;
}
bool low(int f, int j) {
    for (int p = 0; p < 4; p++) {
        int down = j == 1 ? (p & 1) : (p | 1);
        if (label(f, p) == 3 && up(p, j)) return false;
        if (label(f, p) < 2 && label(f, down) == 2) return false;
    }
    return true;
}
bool mixed(int f, int j) {
    if (!sides[0][j][f] || !high(f)) return false;
    for (int p = 0; p < 4; p++) {
        int higher = j == 1 ? (p | 2) : (p & 2);
        if (label(f, p) == 2) return false;
        if (label(f, p) < 2 && label(f, higher) == 3) return false;
    }
    return true;
}
// A row lists the order code of an extra position and the table from each anchor to it.
struct Row {
    int order;
    int t[4];
};
struct Frame {
    int n;
    int F[4][4];
    vector<Row> rows;
    // All ways to relate two extra positions while respecting each anchor.
    Mask options(const Row &d, const Row &e) const {
        auto m = sides[d.order][e.order];
        for (int i = 0; i < n; i++) m &= compat[d.t[i]][e.t[i]];
        return m;
    }
    // Demand products only on distinct positions among the anchors and one extra position d.
    bool supported(const Row &d) const {
        Requirements left[5][5] = {};
        int count = 0;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j <= n; j++) {
                int f = j < n ? F[i][j] : d.t[i];
                left[i][j] = need[f];
                count++;
            }
        for (auto &e : rows) {
            Mask m = options(d, e);
            if (m.none()) continue;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    auto &r = left[i][j];
                    if (r && !(r &= ~give[F[i][j]][e.t[i]][e.t[j]])) count--;
                }
            for (int i = 0; i < n; i++) {
                auto &r = left[i][n];
                if (!r) continue;
                int f = d.t[i];
                for (int w = m._Find_first(); w < 256; w = m._Find_next(w)) {
                    r &= ~give[f][e.t[i]][w];
                    if (!r) {
                        count--;
                        break;
                    }
                }
            }
            if (!count) return true;
        }
        return false;
    }
    // If a product on anchor positions has no remaining witness, the frame fails.
    // Test the most restricted products first to avoid needless row checks.
    bool prune() {
        while (true) {
            vector<array<int, 4>> tests;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) {
                    int f = F[i][j];
                    int count[64] = {};
                    for (auto &d : rows) {
                        for (auto v = give[f][d.t[i]][d.t[j]]; v; v &= v - 1)
                            count[__builtin_ctzll(v)]++;
                    }
                    for (int b = 0; b < 64; b++)
                        if ((need[f] >> b) & 1) tests.push_back({count[b], i, j, b});
                }
            sort(tests.begin(), tests.end());
            vector<int> status(rows.size(), -1);
            auto good = [&](int k) {
                if (status[k] < 0) status[k] = supported(rows[k]);
                return status[k];
            };
            for (auto [num, i, j, b] : tests) {
                bool found = false;
                for (int k = 0; k < (int)rows.size(); k++) {
                    auto &d = rows[k];
                    if (((give[F[i][j]][d.t[i]][d.t[j]] >> b) & 1) && good(k)) {
                        found = true;
                        break;
                    }
                }
                if (!found) return false;
            }
            vector<Row> keep;
            for (int k = 0; k < (int)rows.size(); k++)
                if (good(k)) keep.push_back(rows[k]);
            if (keep.size() == rows.size()) return true;
            rows.swap(keep);
        }
    }
};
// Add a fourth anchor when the triple survives. Choose a product with
// the fewest possible witnesses. Every choice of fourth anchor must fail.
bool fourth(const Frame &B) {
    int count = B.rows.size() + 1, i0 = -1, j0 = -1, b0 = -1;
    for (int i = 0; i < 3; i++)
        for (int j = i + 1; j < 3; j++) {
            int f = B.F[i][j];
            for (int b = 0; b < 64; b++)
                if ((need[f] >> b) & 1) {
                    int num = 0;
                    for (auto d : B.rows)
                        if ((give[f][d.t[i]][d.t[j]] >> b) & 1) num++;
                    if (num < count) {
                        count = num;
                        i0 = i;
                        j0 = j;
                        b0 = b;
                    }
                }
        }
    cout << " reduced to " << B.rows.size() << ", product " << i0 << "," << j0 << "," << b0
         << " with " << count << " possible witnesses" << endl;
    for (auto d : B.rows)
        if ((give[B.F[i0][j0]][d.t[i0]][d.t[j0]] >> b0) & 1) {
            Frame C = B;
            C.n = 4;
            C.rows.clear();
            for (int i = 0; i < 3; i++) C.F[i][3] = d.t[i];
            for (auto e : B.rows) {
                Mask m = B.options(d, e);
                for (int t = m._Find_first(); t < 256; t = m._Find_next(t)) {
                    e.t[3] = t;
                    C.rows.push_back(e);
                }
            }
            cout << "      fourth " << d.order << " " << d.t[0] << " " << d.t[1] << " "
                 << d.t[2] << " " << C.rows.size() << endl;
            if (C.prune()) return false;
        }
    return true;
}
bool reject(int j, int f) {
    Frame A{2, {{0, f}}, {}};
    for (int k = 0; k < 4; k++)
        for (int h = 0; h < 256; h++)
            if (sides[0][k][h] && high(h))
                for (int g = 0; g < 256; g++)
                    if (sides[j][k][g] && low(g, j) && compat[f][h][g])
                        A.rows.push_back({k, {h, g, 0}});
    if (!A.prune()) {
        cout << "  pair fails" << endl;
        return true;
    }
    cout << "  pair rows " << A.rows.size() << endl;
    // Select a red comparison with the fewest potential return rows.
    vector<Row> choices;
    int p0 = -1;
    for (int p = 0; p < 4; p++)
        if (label(f, p) < 2) {
            vector<Row> tmp;
            for (auto w : A.rows)
                if (give[f][w.t[0]][w.t[1]] & bit(p, 2, 3)) tmp.push_back(w);
            if (p0 < 0 || choices.size() > tmp.size()) {
                choices.swap(tmp);
                p0 = p;
            }
        }
    assert(p0 >= 0);
    cout << "  returns " << choices.size() << " at " << p0 << endl;
    for (auto w : choices) {
        Frame B{3, {{0, f, w.t[0]}, {0, 0, w.t[1]}}, {}};
        for (auto d : A.rows) {
            Mask m = A.options(w, d);
            for (int t = m._Find_first(); t < 256; t = m._Find_next(t)) {
                d.t[2] = t;
                B.rows.push_back(d);
            }
        }
        cout << "    " << w.order << " " << w.t[0] << " " << w.t[1] << " " << B.rows.size()
             << flush;
        if (B.prune() && !fourth(B)) {
            cout << " survived" << endl;
            return false;
        }
        cout << " failed" << endl;
    }
    return true;
}
int main() {
    prepare();
    int total = 0;
    // Choose the top vector +,+ red, reverse the red convention to label it 1.
    // In the opposite case flip the spare coordinate to achieve this.
    for (int j : {1, 2})
        for (int f = 0; f < 256; f++)
            if (mixed(f, j) && label(f, 3) == 0) {
                cout << "j " << j << " f " << f << endl;
                if (!reject(j, f)) return 1;
                total++;
            }
    cout << "All " << total << " rejected" << endl;
}
