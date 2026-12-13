// In the three remaining families choose two high probes per class and
// one low probe from each of two different groups. Test a blue comparison
// in the specified low order. Indices 0,...,7 are high, 8,9 low, 10 middle.
#include <bits/stdc++.h>
using namespace std;

struct Profile {
    array<int, 11> a{};
    int parent = -1;
    int &operator[](int i) { return a[i]; }
    int operator[](int i) const { return a[i]; }
};

using Rows = vector<Profile>;
using Marks = array<int, 10>;
using Generic = array<Profile, 10>;
using Bits = bitset<360>;
using Edges = array<array<unsigned char, 180>, 180>;

bool triangle(int c, int b, int a) {
    if (max({a, b, c}) <= 2)
        return c == b && c != a;
    if (min({a, b, c}) >= 3)
        return c != b || c == a;
    return true;
}

bool singleton(const Profile &x) {
    return count(x.a.begin(), x.a.begin() + 8, 3) == 6;
}

bool edge(const Profile &x, const Profile &y, int c, int width) {
    if (c <= 2 && (singleton(x) || singleton(y)))
        for (int i = 0; i < 8; i += 2)
            if (x[i] <= 2 && y[i] <= 2)
                return false;
    for (int j = 0; j < width; j++)
        if (!triangle(c, y[j], x[j]))
            return false;
    return true;
}

vector<pair<int, int>> need[5];

// Require incidence of every label, the ten edges from each point to
// later generic samples, and all legal requests on every remaining edge.
// Union successful projections into out. A decorated row inherits its
// parent's index on the first ten columns.
bool support(const Generic &g, Rows &y, int width, const Edges &base, Edges &out) {
    int n = y.size();
    assert(n <= 360);
    int id[10];
    for (int k = 0; k < 10; k++) {
        id[k] = 0;
        while (id[k] < n && !equal(g[k].a.begin(), g[k].a.begin() + width,
                                   y[id[k]].a.begin()))
            id[k]++;
        if (id[k] == n)
            return false;
    }
    Bits a[360][5], live;
    for (int i = 0; i < n; i++) {
        live.set(i);
        for (int j = 0; j < n; j++)
            for (int c = 1; c <= 4; c++)
                if ((base[y[i].parent][y[j].parent] >> c & 1) && edge(y[i], y[j], c, width))
                    a[i][c].set(j);
    }
    bool changed = true;
    while (changed) {
        changed = false;
        for (int i = 0; i < n; i++) {
            if (!live[i])
                continue;
            bool ok = true;
            for (int k = 0; k < 10; k++)
                if (!a[i][y[i][k]][id[k]])
                    ok = false;
            for (int c = 1; c <= 4; c++)
                if ((a[i][c] & live).none())
                    ok = false;
            if (!ok) {
                live.reset(i);
                changed = true;
            }
        }
        for (int i : id)
            if (!live[i] || !a[i][3][i])
                return false;
        for (int i = 0; i < n; i++)
            if (live[i])
                for (int c : {1, 3}) {
                    Bits possible = a[i][c] & live;
                    for (int j = possible._Find_first(); j < n; j = possible._Find_next(j))
                        for (auto [u, v] : need[c])
                            if ((a[i][u] & a[j][v] & live).none()) {
                                a[i][c].reset(j);
                                a[j][c + 1].reset(i);
                                changed = true;
                                break;
                            }
                }
    }
    Rows retained;
    for (int i = 0; i < n; i++)
        if (live[i]) {
            retained.push_back(y[i]);
            for (int c = 1; c <= 4; c++) {
                Bits possible = a[i][c] & live;
                for (int j = possible._Find_first(); j < n; j = possible._Find_next(j))
                    out[y[i].parent][y[j].parent] |= 1 << c;
            }
        }
    y.swap(retained);
    return true;
}

// W is a return middle at high class i and low column k in its group.
bool mark(const Profile &x, int i, int k, int d) {
    if (x[2 * i] < 3)
        return d == 4;
    if (d == 4)
        return false;
    if (d == 3)
        return x[k] < 3;
    return x[k] != d;
}

// If a point sees W and probe j in the same red sign, then j's generic
// sample must be above W for a high j, below W for a low j.
bool compatible(int label, int j, int markJ, int d) {
    if (d < 3 && label == d && markJ != (j < 8 ? 4 : 3))
        return false;
    return triangle(label, markJ, d);
}

void enumerate(const Generic &g, int i, int k, int r, Marks &m, vector<Marks> &choices) {
    if (r == 10) {
        choices.push_back(m);
        return;
    }
    for (int d = 1; d <= 4; d++) {
        if (!mark(g[r], i, k, d))
            continue;
        if (r < 8 && r / 2 == i && d != 3)
            continue;
        bool ok = true;
        for (int j = 0; j < r; j++)
            if (!compatible(g[r][j], j, m[j], d) || !compatible(g[j][r], r, d, m[j]))
                ok = false;
        if (ok) {
            m[r] = d;
            enumerate(g, i, k, r + 1, m, choices);
        }
    }
}

bool intersect(Edges &base, const Edges &out) {
    bool changed = false;
    for (int i = 0; i < 180; i++)
        for (int j = 0; j < 180; j++) {
            if (base[i][j] & ~out[i][j])
                changed = true;
            base[i][j] &= out[i][j];
        }
    return changed;
}

bool test(Generic g, const Rows &high, int i, int j) {
    for (const auto &x : g)
        for (int r = 0; r < 10; r++)
            if (!edge(x, g[r], x[r], 10))
                return false;
    vector<Marks> choices[2];
    Marks m{};
    enumerate(g, i, 8, 0, m, choices[0]);
    enumerate(g, j, 9, 0, m, choices[1]);
    if (choices[0].empty() || choices[1].empty())
        return false;

    Rows y;
    for (Profile x : high)
        for (int a : {1, 2, 4})
            for (int b : {1, 2, 4}) {
                if ((x[2 * i] < 3 && a < 3) || (x[2 * j] < 3 && b < 3))
                    continue;
                x[8] = a;
                x[9] = b;
                bool ok = true;
                for (int r = 0; r < 10; r++)
                    if (!edge(x, g[r], x[r], 10))
                        ok = false;
                if (ok) {
                    x.parent = y.size();
                    y.push_back(x);
                }
            }
    assert(y.size() <= 180);
    Edges base;
    for (auto &row : base)
        row.fill(30);
    bool changed = true;
    while (changed) {
        Edges out{};
        if (!support(g, y, 10, base, out))
            return false;
        changed = intersect(base, out);
        for (int k : {8, 9}) {
            out = Edges{};
            bool possible = false;
            for (const auto &marks : choices[k - 8]) {
                for (int r = 0; r < 10; r++)
                    g[r][10] = marks[r];
                Rows decorated;
                for (Profile x : y)
                    for (int d = 1; d <= 4; d++) {
                        if (!mark(x, k == 8 ? i : j, k, d))
                            continue;
                        bool ok = true;
                        for (int r = 0; r < 10; r++)
                            if (!compatible(x[r], r, marks[r], d))
                                ok = false;
                        if (ok) {
                            x[10] = d;
                            decorated.push_back(x);
                        }
                    }
                if (support(g, decorated, 11, base, out))
                    possible = true;
            }
            if (!possible)
                return false;
            changed |= intersect(base, out);
        }
    }
    return true;
}

int main() {
    for (int c : {1, 3})
        for (int u = 1; u <= 4; u++)
            for (int v = 1; v <= 4; v++)
                if (triangle(c, v, u))
                    need[c].push_back({u, v});
    Generic g;
    Rows high;
    for (int r = 0; r < 8; r++) {
        string s;
        cin >> s;
        assert(s.size() == 4);
        for (int k = 0; k < 8; k++)
            g[r][k] = s[k / 2] - '0';
        bool seen = false;
        for (const auto &x : high)
            seen |= x.a == g[r].a;
        if (!seen)
            high.push_back(g[r]);
    }
    assert(high.size() == 4);
    Rows singles[4];
    for (int i = 0; i < 4; i++)
        for (int a : {1, 2})
            for (int b : {1, 2}) {
                Profile x;
                x.a.fill(3);
                x[2 * i] = a;
                x[2 * i + 1] = b;
                high.push_back(x);
                singles[i].push_back(x);
            }
    assert(high.size() == 20);
    int cases = 0, survivors = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) {
            if (i == j)
                continue;
            int left = 0;
            for (Profile p : singles[i])
                for (Profile q : singles[j])
                    for (int signs = 0; signs < 16; signs++)
                        for (int b : {1, 2, 4}) {
                            for (int r = 0; r < 8; r++) {
                                int d = 1 + ((signs >> (r % 2)) & 1);
                                int e = 1 + ((signs >> (2 + r % 2)) & 1);
                                g[r][8] = r / 2 == i ? d : 4;
                                g[r][9] = r / 2 == j ? e : 4;
                            }
                            g[8] = p;
                            g[9] = q;
                            g[8][8] = g[8][9] = g[9][9] = 4;
                            g[9][8] = b;
                            cases++;
                            left += test(g, high, i, j);
                        }
            cout << "Low groups " << i << " then " << j << ", survivors " << left << endl;
            survivors += left;
        }
    assert(cases == 9216 && survivors == 0);
}
