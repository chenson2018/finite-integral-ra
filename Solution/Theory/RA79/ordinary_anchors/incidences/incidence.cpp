// g++ -O3 -std=c++17 incidence.cpp -o incidence
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;

template <int n> struct Search {
    static constexpr int limit = 1 << n;

    using Mask = uint64_t;
    using Profile = array<int, n>;
    struct Option {
        int p, q, u;
        Mask coverage;
    };
    using Rows = array<vector<Option>, n>;
    using Stars = array<vector<Mask>, n>;
    using Targets = array<vector<int>, n>;
    Profile N{}, incoming{}, chosen{};
    int columnHigh[64], columnLow[64], columnB[64];
    int active;
    Mask hit[limit], low[limit], generic[n];
    vector<int> sets;
    array<long long, 6> counts{};

    int sizeOf(int x) { return __builtin_popcount(unsigned(x)); }
    int first(int x) {
        assert(x);
        return __builtin_ctz(unsigned(x));
    }
    bool subset(Mask x, Mask y) { return !(x & ~y); }

    // Distinct positions represent each possible value of B_ik. A vector
    // at k has exactly one position for every incoming edge i.
    Stars buildStars() {
        Stars stars;
        fill_n(hit, limit, Mask(0));
        fill_n(low, limit, Mask(0));
        fill_n(generic, n, Mask(0));
        int bit = 0;
        for (int k = 0; k < active; ++k) {
            int loops = 0;
            incoming[k] = 0;
            for (int a = 0; a < n; ++a) {
                if (N[a] & (1 << k))
                    incoming[k] |= 1 << a;
                if (N[a] == (1 << k))
                    loops |= 1 << a;
            }
            assert(sizeOf(incoming[k]) <= 4);
            stars[k] = {0};
            for (int i = 0; i < n; ++i)
                if (incoming[k] & (1 << i)) {
                    vector<Mask> next;
                    for (int B : sets)
                        if (subset(loops | (1 << i), B) && subset(B, incoming[k])) {
                            assert(bit < 64);
                            columnHigh[bit] = i;
                            columnLow[bit] = k;
                            columnB[bit] = B;
                            Mask b = Mask(1) << bit++;
                            for (Mask prev : stars[k])
                                next.push_back(prev | b);
                            for (int p : sets) {
                                if (subset(B, p))
                                    hit[p] |= b;
                                if (p & (1 << k))
                                    low[p] |= b;
                            }
                            for (int a = 0; a < n; ++a)
                                if (B & (1 << a))
                                    generic[a] |= b;
                        }
                    stars[k] = move(next);
                }
        }
        return stars;
    }

    // On a red edge a shared target can be neither a singleton nor
    // one of two common targets.
    bool red(int x, int y) { return !(x & y) || (x != y && sizeOf(x) == 2 && sizeOf(y) == 2); }

    // An ordinary profile with only one active low target might have a
    // second, inactive one. Use a fresh bit to allow that possibility.
    int padded(int u) { return sizeOf(u) == 1 ? u | limit : u; }

    bool valid(int p, int x) {
        for (int i = 0; i < n; ++i)
            if ((p & (1 << i)) && !red(x, N[i]))
                return false;
        for (int k = 0; k < active; ++k)
            if ((x & (1 << k)) && sizeOf(p & incoming[k]) > 1)
                return false;
        return true;
    }

    bool makeRows(Rows &rows) {
        for (int a = 0; a < n; ++a) {
            for (int u = 0; u < (1 << active); ++u)
                if (sizeOf(u) <= 2 && !(u & N[a])) {
                    int outside = 0;
                    for (int i = 0; i < n; ++i)
                        if (!subset(N[i], N[a] | u))
                            outside |= 1 << i;
                    if (sizeOf(outside) > 4)
                        continue;
                    for (int p : sets)
                        if (!(p & (1 << a)) && valid(p, N[a])) {
                            for (int q : sets)
                                if (!(p & q) && subset(outside, p | q) && valid(q, padded(u))) {
                                    Mask cover = hit[p] | generic[a] | hit[q] | low[u];
                                    rows[a].push_back({p, q, u, cover});
                                }
                        }
                }
            if (rows[a].empty())
                return false;
        }
        return true;
    }

    bool splitters(Rows &rows, Stars &stars) {
        bool changed;
        do {
            changed = false;
            for (int k = 0; k < active; ++k)
                for (auto &options : rows) {
                    auto &column = stars[k];
                    vector<bool> used(column.size(), false);
                    int keep = 0;
                    for (Option o : options) {
                        bool ok = false;
                        for (int j = 0; j < int(column.size()); ++j)
                            if (subset(column[j], o.coverage))
                                used[j] = ok = true;
                        if (ok)
                            options[keep++] = o;
                    }
                    if (!keep)
                        return false;
                    if (keep < int(options.size()))
                        changed = true;
                    options.resize(keep);
                    keep = 0;
                    for (int j = 0; j < int(column.size()); ++j)
                        if (used[j])
                            column[keep++] = column[j];
                    if (keep < int(column.size()))
                        changed = true;
                    column.resize(keep);
                }
        } while (changed);
        return true;
    }

    bool coverable(Mask cover, const Stars &stars) {
        for (int k = 0; k < active; ++k) {
            bool ok = false;
            for (Mask v : stars[k])
                if (subset(v, cover)) {
                    ok = true;
                    break;
                }
            if (!ok)
                return false;
        }
        return true;
    }

    bool path(int pair, Mask fromLow, const Targets &targets, const Stars &stars) {
        if (sizeOf(pair) == 1)
            return true;
        int i = first(pair), j = first(pair & (pair - 1));
        Mask base = hit[pair] | fromLow | generic[i] | generic[j];
        for (int p : targets[i])
            if (red(p, pair))
                for (int q : targets[j])
                    if (red(q, pair))
                        if (coverable(base | hit[p] | hit[q], stars))
                            return true;
        return false;
    }

    bool paths(Rows &rows, const Stars &stars, Targets &targets) {
        bool changed;
        do {
            changed = false;
            for (int a = 0; a < n; ++a) {
                bool seen[limit] = {};
                targets[a].clear();
                for (Option o : rows[a])
                    if (!seen[o.p]) {
                        targets[a].push_back(o.p);
                        seen[o.p] = true;
                    }
            }
            for (int a = 0; a < n; ++a) {
                int keep = 0;
                for (Option o : rows[a])
                    if (path(o.p, generic[a], targets, stars) &&
                        path(o.q, low[o.u], targets, stars))
                        rows[a][keep++] = o;
                if (!keep)
                    return false;
                if (keep < int(rows[a].size()))
                    changed = true;
                rows[a].resize(keep);
            }
        } while (changed);
        return true;
    }

    // Last step: use a single choice of high targets for each generic row.
    bool consistent(int t, Mask required) {
        for (int a = 0; a < n; ++a)
            if (chosen[a]) {
                if ((chosen[a] & (1 << t)) || (chosen[t] & (1 << a)))
                    if (!red(chosen[a], chosen[t]) || !red(N[a], N[t]))
                        return false;
                if (sizeOf(chosen[a]) == 1)
                    continue;
                int i = first(chosen[a]), j = first(chosen[a] & (chosen[a] - 1));
                if (chosen[i] && chosen[j]) {
                    Mask cover = generic[a] | generic[i] | generic[j] | hit[chosen[a]] |
                                 hit[chosen[i]] | hit[chosen[j]];
                    if (!subset(required, cover))
                        return false;
                }
            }
        return true;
    }

    // A sign variable and its opposite use consecutive identifiers.
    struct Signs {
        int parent[512];
        Signs() {
            for (int i = 0; i < 512; ++i)
                parent[i] = i;
        }
        int root(int i) {
            if (parent[i] != i)
                parent[i] = root(parent[i]);
            return parent[i];
        }
        bool equal(int a, int b) {
            if (root(a) == root(b))
                return true;
            if (root(a) == root(b ^ 1))
                return false;
            parent[root(a)] = root(b);
            parent[root(a ^ 1)] = root(b ^ 1);
            return true;
        }
        bool triangle(int c, int b, int a) { return equal(c, b) && equal(c, a ^ 1); }
    };

    bool signs(Mask required) {
        Signs d;
        auto highSign = [&](int a, int i) { return 2 * a + (first(chosen[a]) != i); };
        auto lowSign = [&](int a, int k) { return 2 * (n + a) + (first(N[a]) != k); };
        auto middleSign = [](int a, int t) { return 2 * (2 * n + n * t + a); };

        // Red edges to later high samples.
        for (int a = 0; a < n; ++a) {
            for (int r = chosen[a]; r; r &= r - 1) {
                int i = first(r), c = highSign(a, i);
                for (int s = N[a] & N[i]; s; s &= s - 1) {
                    int k = first(s);
                    if (!d.triangle(c, lowSign(i, k), lowSign(a, k)))
                        return false;
                }
                for (int s = chosen[a] & chosen[i]; s; s &= s - 1) {
                    int h = first(s);
                    if (!d.triangle(c, highSign(i, h), highSign(a, h)))
                        return false;
                }
            }
        }

        // Only use middle labels already forced to be red.
        int t = 0;
        for (Mask r = required; r; r &= r - 1, ++t) {
            int b = __builtin_ctzll(r);
            int h = columnHigh[b], k = columnLow[b];
            auto forced = [&](int a) {
                return chosen[a] && !((hit[chosen[a]] | generic[a]) & (Mask(1) << b));
            };
            for (int a = 0; a < n; ++a)
                if (forced(a)) {
                    int w = middleSign(a, t);
                    if ((chosen[a] & (1 << h)) && !d.equal(w, highSign(a, h) ^ 1))
                        return false;
                    if ((N[a] & (1 << k)) && !d.equal(w, lowSign(a, k) ^ 1))
                        return false;
                    for (int s = chosen[a]; s; s &= s - 1) {
                        int i = first(s);
                        if (forced(i) && !d.triangle(highSign(a, i), middleSign(i, t), w))
                            return false;
                    }
                }
        }
        return true;
    }

    // Canonical code for an unsigned six-class configuration. Relabel high
    // indices simultaneously on rows and columns, and low indices freely.
    using Key = array<int, 2 * n>;
    Key canonical(Profile p, Profile l) {
        Profile perm, pos;
        iota(perm.begin(), perm.end(), 0);
        Key best;
        best.fill(limit);
        do {
            for (int i = 0; i < n; ++i)
                pos[perm[i]] = i;
            Key key{};
            for (int i = 0; i < n; ++i) {
                int a = perm[i];
                for (int r = p[a]; r; r &= r - 1)
                    key[i] |= 1 << pos[first(r)];
                if (key[i] != best[i]) {
                    if (key[i] > best[i]) {
                        key[0] = limit;
                        break;
                    }
                    for (++i; i < n; ++i)
                        for (int r = p[perm[i]]; r; r &= r - 1)
                            key[i] |= 1 << pos[first(r)];
                    break;
                }
            }
            if (key[0] == limit)
                continue;
            for (int i = 0; i < n; ++i)
                for (int r = l[perm[i]]; r; r &= r - 1)
                    key[n + first(r)] |= 1 << i;
            sort(key.begin() + n, key.end());
            best = min(best, key);
        } while (next_permutation(perm.begin(), perm.end()));
        return best;
    }
    struct State {
        Key key;
        vector<vector<Key>> replacements;
    };
    vector<State> states;

    // For a singleton row a at high i, change the representative of i
    // to reverse the sign at one ordinary sample x of a.
    bool alternate(int a, int i, Mask required, vector<Key> *out = nullptr) {
        Mask shared = required & ~(hit[chosen[a]] | generic[a] | hit[chosen[i]] | generic[i]);
        int forbidden = N[a] & N[i];
        for (int p : sets)
            if (!(p & (1 << i))) {
                int needed = 0;
                for (Mask r = shared & ~hit[p]; r; r &= r - 1) {
                    int b = __builtin_ctzll(r);
                    // A mark 3 at the new row would add i to B unless already there.
                    if (!(columnB[b] & (1 << i)) && sizeOf(columnB[b]) == 2) {
                        needed = limit;
                        break;
                    }
                    needed |= 1 << columnLow[b];
                }
                if (needed >= limit || sizeOf(needed) > 2 || (needed & forbidden))
                    continue;
                for (int l : sets)
                    if (subset(needed, l) && !(l & forbidden)) {
                        bool ok = true;
                        for (int j = 0; j < n; ++j)
                            if (i != j) {
                                if ((p & (1 << j)) || (chosen[j] & (1 << i))) {
                                    if (!red(l, N[j]) || (chosen[j] && !red(p, chosen[j])))
                                        ok = false;
                                }
                            }
                        if (ok) {
                            if (!out)
                                return true;
                            Profile p2 = chosen, l2 = N;
                            p2[i] = p;
                            l2[i] = l;
                            out->push_back(canonical(p2, l2));
                        }
                    }
            }
        return false;
    }

    bool signedTests(Mask required) {
        if (!signs(required))
            return false;
        for (int a = 0; a < n; ++a)
            if (sizeOf(chosen[a]) == 1) {
                int i = first(chosen[a]);
                if (chosen[i] && !alternate(a, i, required))
                    return false;
            }
        return true;
    }

    void residual(Mask required) {
        ++counts[5];
        if constexpr (n == 6) {
            State state{canonical(chosen, N), {}};
            for (int a = 0; a < n; ++a)
                if (sizeOf(chosen[a]) == 1) {
                    auto &changes = state.replacements.emplace_back();
                    alternate(a, first(chosen[a]), required, &changes);
                    assert(!changes.empty());
                }
            states.push_back(move(state));
            return;
        }
        assert(n == 8);
        int other = 0;
        for (int a = 0; a < n; ++a) {
            if (sizeOf(N[a]) == 1 && sizeOf(incoming[first(N[a])]) == 2) {
                int b = first(incoming[first(N[a])] ^ (1 << a));
                if (N[b] == N[a])
                    continue;
            }
            other |= 1 << a;
        }
        assert(sizeOf(other) == 2);
        for (int p : chosen)
            assert(sizeOf(p) == 1 && subset(p, other));
    }

    void assign(int depth, Mask required, const Targets &targets) {
        if (depth == n) {
            residual(required);
            return;
        }
        int t = -1;
        for (int a = 0; a < n; ++a)
            if (!chosen[a])
                if (t < 0 || targets[a].size() < targets[t].size())
                    t = a;
        for (int p : targets[t]) {
            if (sizeOf(p) == 1 && !(hit[p] & required))
                continue;
            chosen[t] = p;
            if (consistent(t, required) && (n == 8 || signedTests(required)))
                assign(depth + 1, required, targets);
            chosen[t] = 0;
        }
    }

    void fixStars(int k, const Rows &rows, Stars &stars, Mask required) {
        if (k == active) {
            ++counts[3];
            Rows reduced = rows;
            Targets targets;
            if (!paths(reduced, stars, targets))
                return;
            ++counts[4];
            assign(0, required, targets);
            return;
        }
        vector<Mask> all = move(stars[k]);
        for (Mask v : all) {
            Rows next;
            bool ok = true;
            for (int a = 0; a < n && ok; ++a) {
                for (Option o : rows[a])
                    if (subset(v, o.coverage))
                        next[a].push_back(o);
                if (next[a].empty())
                    ok = false;
            }
            if (ok) {
                stars[k] = {v};
                fixStars(k + 1, next, stars, required | v);
            }
        }
        stars[k] = move(all);
    }

    void test() {
        ++counts[0];
        active = 0;
        for (int s : N) {
            assert(s > 0 && s < limit);
            while ((1 << active) <= s)
                ++active;
        }
        Stars stars = buildStars();
        Rows rows;
        Targets targets;
        if (!makeRows(rows))
            return;
        while (true) {
            if (!splitters(rows, stars))
                return;
            size_t before = 0;
            for (auto &r : rows)
                before += r.size();
            if (!paths(rows, stars, targets))
                return;
            for (auto &r : rows)
                before -= r.size();
            if (!before)
                break;
        }
        auto previous = counts[5];
        ++counts[1];
        fixStars(0, rows, stars, 0);
        if (previous != counts[5]) {
            ++counts[2];
            for (int g : N)
                cout << g << ' ';
            cout << "| " << counts[5] - previous << endl;
        }
    }

    void closeSix() {
        size_t before;
        do {
            before = states.size();
            set<Key> alive;
            for (const auto &s : states)
                alive.insert(s.key);
            auto impossible = [&](const State &s) {
                for (const auto &v : s.replacements)
                    if (none_of(v.begin(), v.end(), [&](Key k) { return alive.count(k); }))
                        return true;
                return false;
            };
            states.erase(remove_if(states.begin(), states.end(), impossible), states.end());
            cout << before << " states, " << alive.size() << " keys, " << states.size()
                 << " retained" << endl;
        } while (before != states.size());

        set<Profile> high;
        for (const auto &s : states) {
            Profile p;
            copy_n(s.key.begin(), n, p.begin());
            high.insert(p);
        }
        for (auto p : high) {
            cout << "shape";
            for (int v : p)
                cout << ' ' << v;
            cout << endl;
        }
        for (Profile p :
             vector<Profile>{{6, 5, 48, 48, 5, 6}, {6, 9, 48, 48, 6, 9}, {12, 12, 48, 48, 3, 3}}) {
            Key k = canonical(p, {});
            copy_n(k.begin(), n, p.begin());
            assert(high.erase(p));
        }
        assert(high.empty());
    }

    void run() {
        for (int s = 1; s < limit; ++s)
            if (sizeOf(s) <= 2)
                sets.push_back(s);
        while (cin >> N[0]) {
            for (int i = 1; i < n; ++i) {
                cin >> N[i];
                assert(cin);
            }
            test();
        }
        if constexpr (n == 6)
            closeSix();
        else if constexpr (n == 7)
            assert((counts == array<long long, 6>{1730, 801, 0, 1469189, 3271, 0}));
        else
            assert((counts == array<long long, 6>{3207, 45, 4, 1691911, 11, 256}));
        for (auto c : counts)
            cout << c << ' ';
        cout << endl;
    }
};

int main(int argc, char **argv) {
    if (argc == 2 && string(argv[1]) == "8")
        Search<8>().run();
    else if (argc == 2 && string(argv[1]) == "7")
        Search<7>().run();
    else if (argc == 2 && string(argv[1]) == "6")
        Search<6>().run();
    else
        return 1;
}
