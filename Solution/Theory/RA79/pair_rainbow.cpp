// Released under Apache 2.0 license as described in the file LICENSE.
//
// Check rainbow returns for 79₈₃ after two deletions, separately from Lean.
// g++ -O3 -std=c++17 pair_rainbow.cpp -o /tmp/pair_rainbow && /tmp/pair_rainbow
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using Word = std::uint64_t;
using Row = std::array<int, 3>;
using Pair = std::pair<int, int>;
constexpr int converse[] = {0, 2, 1, 4, 3};
constexpr int bit(int d) { return 1 << d; }
constexpr int red = bit(1) | bit(2);

// Separator.lean, labels 0, r, R, s, S. A path labelled a,b may span c.
bool allowed(int a, int b, int c) {
    constexpr Word table[] = {0xac93decf05041041ULL, 0x16ffbd0fbbde47bdULL};
    int index = 25 * a + 5 * b + c;
    return (table[index / 64] >> (index % 64)) & 1;
}

// For an edge labelled d, record each required pair of outgoing labels
// from its endpoints to a common witness. Identity factors are automatic.
const auto required = [] {
    std::array<std::vector<Pair>, 5> result;
    for (int d = 0; d < 5; ++d)
        for (int a = 1; a < 5; ++a)
            for (int b = 1; b < 5; ++b)
                if (allowed(a, b, d)) result[d].emplace_back(a, converse[b]);
    return result;
}();

struct Graph {
    int n;
    std::vector<int> masks;
    explicit Graph(int size) : n(size), masks(n * n) {}
    int &at(int i, int j) { return masks[n * i + j]; }
    int at(int i, int j) const { return masks[n * i + j]; }
    bool live(int i) const { return at(i, i) & bit(0); }

    // Delete edges with impossible endpoints or missing witnesses, maintaining
    // converse symmetry. A bitset gives all destinations of one labelled step.
    void close() {
        int words = (n + 63) / 64;
        std::vector<Word> sets(n * 5 * words);
        auto dest = [&](int i, int d) { return sets.data() + (5 * i + d) * words; };
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                for (int m = at(i, j); m; m &= m - 1)
                    dest(i, __builtin_ctz(m))[j / 64] |= Word{1} << (j % 64);

        auto erase = [&](int i, int j, int d) {
            at(i, j) &= ~bit(d);
            dest(i, d)[j / 64] &= ~(Word{1} << (j % 64));
        };
        auto supported = [&](int i, int j, int d) {
            if (!live(i) || !live(j)) return false;
            for (auto [a, b] : required[d]) {
                auto x = dest(i, a), y = dest(j, b);
                int w = 0;
                while (w < words && !(x[w] & y[w])) ++w;
                if (w == words) return false;
            }
            return true;
        };
        bool changed;
        do {
            changed = false;
            for (int i = 0; i < n; ++i)
                for (int j = i; j < n; ++j)
                    for (int m = at(i, j); m; m &= m - 1) {
                        int d = __builtin_ctz(m);
                        if (!supported(i, j, d)) {
                            erase(i, j, d);
                            erase(j, i, converse[d]);
                            changed = true;
                        }
                    }
        } while (changed);
    }

    // Fix a point of type p. Split each type by the label from that point.
    Graph expand(int p, std::vector<Pair> &types) const {
        for (int j = 0; j < n; ++j)
            for (int d = 0; d < 5; ++d)
                if (at(p, j) & bit(d)) types.emplace_back(j, d);
        Graph h(types.size());
        for (int i = 0; i < h.n; ++i)
            for (int j = 0; j < h.n; ++j) {
                auto [a, x] = types[i];
                auto [b, y] = types[j];
                for (int m = at(a, b); m; m &= m - 1) {
                    int d = __builtin_ctz(m);
                    if ((d || i == j) && allowed(x, d, y)) h.at(i, j) |= bit(d);
                }
            }
        h.close();
        return h;
    }

    // If (p,j,d) were realised, expanding at its first endpoint would
    // preserve the identity loop of the refined type (j,d).
    bool prune(int p) {
        std::vector<Pair> types;
        Graph h = expand(p, types);
        bool changed = false;
        for (int i = 0; i < h.n; ++i) {
            if (h.live(i)) continue;
            auto [j, d] = types[i];
            at(p, j) &= ~bit(d);
            at(j, p) &= ~bit(converse[d]);
            changed = true;
        }
        if (changed) close();
        return changed;
    }
};

// Outgoing labels to high, low, middle. Normalise high -> low to label 2.
struct Base {
    std::vector<Row> rows;
    Graph edges{0};
    std::vector<Pair> ordinary; // row and colour
    Base() {
        for (int h : {1, 2, 3})
            for (int l : {1, 2, 4})
                for (int w = 1; w < 5; ++w)
                    if (allowed(h, 2, l) && allowed(h, 3, w) && allowed(w, 3, l))
                        rows.push_back({h, l, w});
        edges = Graph(rows.size());
        for (int i = 0; i < edges.n; ++i)
            for (int j = 0; j < edges.n; ++j)
                for (int d = (i != j); d < 5; ++d) {
                    bool ok = true;
                    for (int t = 0; t < 3; ++t)
                        if (!allowed(d, rows[j][t], rows[i][t])) ok = false;
                    if (ok) edges.at(i, j) |= bit(d);
                }
        edges.close();
        int count = 0;
        for (int i = 0; i < edges.n; ++i) {
            if (!edges.live(i)) continue;
            ++count;
            for (int t = 0; t < 3; ++t)
                if (rows[i][t] > 2) ordinary.emplace_back(i, t);
        }
        if (count != 12 || ordinary.size() != 18) throw std::logic_error("unexpected base");
    }

    // The middle label of each exception is bucketed as red (2), 3 or 4.
    // Different incident edges may use different compatible rows.
    Graph initial(int a, int b, int d) const {
        Graph g(20);
        for (int i = 0; i < 18; ++i) {
            auto [r, c] = ordinary[i];
            for (int j = 0; j < 18; ++j) {
                auto [s, t] = ordinary[j];
                g.at(i, j) = edges.at(r, s);
                if (i != j) g.at(i, j) &= ~bit(0);
                if (c == t) g.at(i, j) &= ~red;
            }
            for (int e : {18, 19})
                for (int s = 0; s < edges.n; ++s)
                    if (std::max(2, rows[s][2]) == (e == 18 ? a : b)) {
                        g.at(i, e) |= edges.at(r, s) & ~bit(0);
                        g.at(e, i) |= edges.at(s, r) & ~bit(0);
                    }
        }
        g.at(18, 18) = g.at(19, 19) = bit(0);
        g.at(18, 19) = bit(d);
        g.at(19, 18) = bit(converse[d]);
        g.close();
        return g;
    }
};

bool check(const Base &base, int a, int b, int d) {
    std::cout << a << ' ' << b << ' ' << d << "  ";
    Graph initial = base.initial(a, b, d);
    if (!(initial.at(18, 19) & bit(d))) {
        std::cout << "exceptional edge eliminated\n";
        return true;
    }
    std::vector<Pair> first, second;
    Graph h = initial.expand(18, first);
    auto f = std::find(first.begin(), first.end(), Pair{19, d});
    if (f == first.end()) throw std::logic_error("missing second exception");
    Graph g = h.expand(f - first.begin(), second);

    // Two red buckets require all three ordinary red neighbourhoods to
    // be independent. Otherwise check just the middle neighbourhood.
    std::vector<int> coordinates(g.n);
    for (int i = 0; i < g.n; ++i) {
        int original = first[second[i].first].first;
        if (original >= 18) continue;
        Row r = base.rows[base.ordinary[original].first];
        for (int t = (a == 2 && b == 2 ? 0 : 2); t < 3; ++t)
            if (r[t] <= 2) coordinates[i] |= bit(t);
    }
    auto candidates = [&] {
        int count = 0;
        for (int i = 0; i < g.n; ++i)
            for (int j = 0; j < g.n; ++j)
                if ((coordinates[i] & coordinates[j]) && (g.at(i, j) & bit(1))) ++count;
        return count;
    };
    int before = candidates();
    // Try endpoints of candidate edges first, then all surviving types.
    for (bool all : {false, true}) {
        bool changed;
        do {
            changed = false;
            for (int i = 0; i < g.n; ++i) {
                if (!g.live(i)) continue;
                bool needed = all;
                for (int j = 0; !needed && j < g.n; ++j)
                    needed = (coordinates[i] & coordinates[j]) && (g.at(i, j) & red);
                if (needed && g.prune(i)) changed = true;
            }
        } while (changed && candidates());
        if (!candidates()) break;
    }
    int after = candidates();
    std::cout << g.n << "  " << before << "  " << after << std::endl;
    return after == 0;
}
} // namespace

int main() {
    Base base;
    bool ok = true;
    std::cout << "a b d  types  candidates  remaining\n";
    // Swapping the two exceptions exchanges buckets and reverses d.
    for (int a : {2, 3, 4})
        for (int b = a; b <= 4; ++b)
            for (int d : {1, 2, 3, 4})
                if (a < b || d == 1 || d == 3)
                    if (!check(base, a, b, d)) ok = false;
    return ok ? 0 : 1;
}
