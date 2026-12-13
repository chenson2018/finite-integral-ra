// Necessary conditions for profiles and edges. Input from check.py.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;

constexpr int limit = 8192;
int words;
struct Mask {
    uint64_t data[limit / 64] = {};
    void add(int i) { data[i / 64] |= 1ULL << (i % 64); }
    void remove(int i) { data[i / 64] &= ~(1ULL << (i % 64)); }
    bool has(int i) const { return data[i / 64] >> (i % 64) & 1; }
    bool meets(const Mask& m) const {
        for (int i = 0; i < words; ++i)
            if (data[i] & m.data[i]) return true;
        return false;
    }
};

constexpr int input[] = {0, 1, 1, 2, 2, 0};
constexpr int output[] = {1, 0, 2, 1, 0, 2};
constexpr int other[] = {5, 2, 1, 4, 3, 0};
int signs[6];
using Row = array<int, 6>;
struct Profile {
    Row p, h, w, low;
    bool forces[3] = {};

    // At this point the mark to a bounded return from input k must be red.
    void compute_forces() {
        for (int k = 0; k < 3; ++k) {
            for (int d : {1, 2}) {
                bool allowed = true;
                for (int j = 0; j < 6; ++j) {
                    if ((p[j] & d) && output[j] != k) allowed = false;
                    if (k != input[j] && k != output[j] && (p[j] & 3))
                        if (d != signs[j] || (p[j] & signs[j])) allowed = false;
                }
                if (allowed) forces[k] = true;
            }
        }
    }
};

bool red(const Profile& a, const Profile& b) {
    for (int i = 0; i < 6; ++i) {
        if ((a.p[i] & 1) && !(b.p[i] & 4)) return false;
        if ((b.p[i] & 2) && !(a.p[i] & 4)) return false;
        if (a.h[i] < 3 && b.h[i] < 3 && (a.h[i] != 2 || b.h[i] != 1)) return false;
        if (a.w[i] < 3 && b.w[i] < 3 && (a.w[i] != 2 || b.w[i] != 1)) return false;
        if (a.w[i] == 3 && b.w[i] == 3 && (a.low[i] == 1 || b.low[i] == 2)) return false;
    }
    return true;
}

bool blue(const Profile& a, const Profile& b) {
    for (int i = 0; i < 6; ++i) {
        if (a.w[i] == 4 && b.w[i] == 3) return false;
        if (b.forces[input[i]]) continue;
        if (a.h[i] != 3 && b.h[i] == 3) return false;
        if (!(a.p[i] & 4) && (b.p[i] & 4)) return false;
        if (a.p[i] != 4 && b.p[i] == 4) return false;
    }
    return true;
}

// Edge array indices 0,1,2,3 correspond to labels 1,2,3,4.
bool legal(int xy, int yz, int xz) {
    if (xy < 2 && yz < 2 && xz < 2) return xy == yz && xy != xz;
    if (xy >= 2 && yz >= 2 && xz >= 2) return xy != yz || xy == xz;
    return true;
}

int main() {
    int n;
    cin >> n;
    assert(cin && 0 <= n && n <= limit);
    words = (n + 63) / 64;
    for (int& d : signs) cin >> d;
    vector<Profile> profiles(n);
    Mask live, generic[6][2];
    for (int i = 0; i < n; ++i) {
        Profile& a = profiles[i];
        int g;
        cin >> g;
        for (Row* r : {&a.p, &a.h, &a.w, &a.low})
            for (int& v : *r) cin >> v;
        assert(cin && -1 <= g && g < 12);
        a.compute_forces();
        if (g >= 0) {
            generic[g / 2][0].add(i);
            if (g % 2 == 0) generic[g / 2][1].add(i);
        }
        live.add(i);
    }
    vector<array<Mask, 4>> edges(n);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            if (red(profiles[i], profiles[j])) {
                edges[i][0].add(j);
                edges[j][1].add(i);
            }
            if (blue(profiles[i], profiles[j])) {
                edges[i][2].add(j);
                edges[j][3].add(i);
            }
        }
    }
    vector<pair<int, int>> needs[4];
    for (int d : {0, 2})
        for (int a = 0; a < 4; ++a)
            for (int b = 0; b < 4; ++b)
                if (legal(d, b, a)) needs[d].emplace_back(a, b);

    bool changed;
    do {
        changed = false;
        for (int i = 0; i < n; ++i) if (live.has(i)) {
            auto& e = edges[i];
            for (int d : {0, 2}) {
                for (int u = 0; u < words; ++u) {
                    for (uint64_t z = e[d].data[u]; z; z &= z - 1) {
                        int j = u * 64 + __builtin_ctzll(z);
                        for (auto [a, b] : needs[d]) {
                            if (e[a].meets(edges[j][b])) continue;
                            e[d].remove(j);
                            edges[j][d ^ 1].remove(i);
                            changed = true;
                            break;
                        }
                    }
                }
            }
            bool ok = true;
            const Row& p = profiles[i].p;
            for (int k = 0; k < 6; ++k) {
                for (int r = 0; r < 3; ++r) if (p[k] & (1 << r)) {
                    bool split = r == 2 && (p[k] != 4 || p[other[k]] != 4);
                    if (!e[r].meets(generic[k][split])) ok = false;
                }
            }
            for (const auto& m : e) if (!m.meets(live)) ok = false;
            if (!ok) {
                for (auto& row : edges) for (auto& m : row) m.remove(i);
                live.remove(i);
                changed = true;
            }
        }
    } while (changed);

    for (int i = 0; i < n; ++i) if (live.has(i)) {
        for (int j : profiles[i].p) cout << j << ' ';
        for (int j : profiles[i].h) cout << j << ' ';
        cout << '\n';
    }
}
