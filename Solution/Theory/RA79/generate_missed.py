"""Generate the finite obstruction to MissedTable.

Run with python3 generate_missed.py. The output consists of Lean declarations
for the ordered edge variables and tests (MissedEdges), proofs from the
sampled witnesses (MissedRealize), and a contradiction (MissedConflict).
All three files are verified by Lean. No solver or Python calls are used
in the resulting proofs.

A role followed by one digit is a probe at that position. Two digits specify
the two inputs to a witness function. Ordered edges forget unused positions
and retain the relative order of their inputs. Even IDs have canonical
orientation, and transposing an edge toggles the low bit.

The first pass keeps a small set of tests supporting a fixed split tree.
The second pass records deductions as Lean terms, pruning unused steps.
"""

from collections import Counter, defaultdict
from itertools import combinations, product

conv = [0, 2, 1, 4, 3]
# Represent the possible values of each oriented edge by a bit set.
op = [sum(1 << conv[d] for d in range(5) if v >> d & 1) for v in range(32)]


def valid(a, b, c):
    if not a:
        return b == c
    if not b:
        return a == c
    if not c:
        return a == conv[b]
    if max(a, b, c) < 3:
        return a == b == conv[c]
    return not (a == b == conv[c] and a >= 3)


prop = [
    [
        sum(
            1 << c
            for c in range(5)
            if any(
                valid(a, b, c)
                for a, b in product(range(5), repeat=2)
                if x >> a & 1 and y >> b & 1
            )
        )
        for y in range(32)
    ]
    for x in range(32)
]
P = [(r, i) for r in "xym" for i in range(4)]
P += [(r, i, j) for r in "qvrubc" for i, j in combinations(range(4), 2)]
keys = {}


def edge(x, y):
    if x > y:
        return edge(y, x) ^ 1
    order = sorted(set(x[1:] + y[1:]))
    k = x[0] + y[0] + "".join(str(order.index(i)) for i in x[1:] + y[1:])
    return keys.setdefault(k, 2 * len(keys))


tri = {(edge(x, y), edge(y, z), edge(x, z)) for x, y, z in combinations(P, 3)}


def name(*args):
    return " ".join("".join(map(str, a)) for a in args)


labels = {}


def register(R, S):
    if R not in labels or (max(S), S) < (max(labels[R]), labels[R]):
        labels[R] = S


for x, y, z in combinations(P, 3):
    if set(x[1:] + y[1:] + z[1:]) == set(range(max(x[1:] + y[1:] + z[1:]) + 1)):
        register((edge(x, y), edge(y, z), edge(x, z)), name(x, y, z))
roots = set()
for i, j in combinations(range(4), 2):
    free = [p for p in P if not set(p[1:]).intersection(range(i, j + 1))]
    seq = [
        (p, tuple(j if k == i else k for k in p))
        for p in P
        if i in p and not set(p[1:]).intersection(range(i + 1, j + 1))
    ]
    for (a, b), (c, d), t in product(seq, seq, free):
        # Change a root index unused by the varying roles. h+1/2 only
        # encodes the order type of the two root copies.
        for h in set(t[1:]) - set(a[1:] + c[1:]):
            w = tuple(k + 0.5 if k == h else k for k in t)
            rr = (edge(a, d), edge(b, c), edge(t, a), edge(t, c), edge(t, w))
            register(rr, name(a, b, c, d, t) + "@" + str(h))
            roots.add(rr)
initial = {}
init = [31] * (len(keys) * 2)


def fix(x, y, k):
    v = edge(x, y)
    initial[(v, k)] = name(x, y)
    init[v] &= k
    init[v ^ 1] &= op[k]


for a, b, k in [
    ("x", "x", 4),
    ("y", "y", 3),
    ("m", "m", 4),
    ("y", "x", 1),
    ("y", "m", 3),
    ("x", "m", 4),
    ("m", "x", 4),
]:
    fix((a, 0), (b, 1), 1 << k)
for t in "xm":
    fix((t, 0), ("y", 1), 6)
q, v, r, u, b, c = [(t, 0, 1) for t in "qvrubc"]
i, j = ("y", 0), ("y", 1)
for x, y in [(q, j), (j, r), (q, b), (b, i)]:
    fix(x, y, 2)
for x, y in [(j, v), (v, q), (q, i), (j, u), (u, r), (r, i), (i, c), (c, b)]:
    fix(x, y, 8)
for w in [q, v, r, u, b, c]:
    fix(w, ("y", 2), 15)
    fix(w, ("x", 2), 23)
adj = defaultdict(list)

seen = Counter()
names = {v: k for k, v in keys.items()}


def check(V, changes, tree, why):
    pending = set(changes)
    while pending:
        for rule in adj[pending.pop()]:
            if len(rule) == 3:
                i, j, k = rule
                opts = (
                    (i, prop[V[k]][V[j ^ 1]]),
                    (j, prop[V[i ^ 1]][V[k]]),
                    (k, prop[V[i]][V[j]]),
                )
            else:
                # Two copies of a common root must coincide if the roles
                # have a red strict half and a blue strict half.
                bad = (6, 24, 6, 6, 30)
                possible = [
                    (t, 31 ^ mask) for t, mask in zip(rule, bad) if V[t] & ~mask
                ]
                if len(possible) > 1:
                    continue
                if not possible:
                    return reasons(rule, why)
                opts = possible
            for t, mask in opts:
                a = V[t] & mask
                if not a:
                    return reasons(rule, why)
                if a != V[t]:
                    why[t // 2] = reasons(rule, why)
                    pending.add(t // 2)
                    V[t] = a
                    V[t ^ 1] = op[a]
    if not tree:
        return None
    h = keys[tree[0]]
    more = tree[1] if len(tree) > 1 else {}
    seen[tree[0]] += 1
    used = why[h // 2]
    for d in range(5):
        if V[h] >> d & 1:
            W = V.copy()
            W[h] = 1 << d
            W[h ^ 1] = op[1 << d]
            u = check(W, [h // 2], more.get(d), why.copy())
            if u is None:
                return None
            used |= u
    return used


tree = (
    "ry012",
    {
        3: (
            "ry021",
            {
                2: (
                    "uy120",
                    {
                        4: (
                            "uu0102",
                            {
                                3: ("qx012", {2: ("qq0102", {}), 4: ("vx021", {})}),
                                4: ("qq0102", {}),
                            },
                        )
                    },
                ),
                3: (
                    "uy021",
                    {
                        1: (
                            "qy021",
                            {
                                1: (
                                    "qx021",
                                    {
                                        2: (
                                            "vx021",
                                            {
                                                2: ("cq1202", {}),
                                                4: (
                                                    "mr102",
                                                    {
                                                        2: (
                                                            "rv0201",
                                                            {
                                                                3: (
                                                                    "uv0201",
                                                                    {
                                                                        2: (
                                                                            "by021",
                                                                            {
                                                                                3: (
                                                                                    "bx021",
                                                                                    {
                                                                                        3: (
                                                                                            "cx021",
                                                                                            {},
                                                                                        )
                                                                                    },
                                                                                )
                                                                            },
                                                                        )
                                                                    },
                                                                )
                                                            },
                                                        )
                                                    },
                                                ),
                                            },
                                        )
                                    },
                                ),
                                3: ("vx021", {}),
                            },
                        ),
                        2: (
                            "vy012",
                            {
                                1: ("cx120", {}),
                                3: ("qy021", {1: ("vx021", {4: ("mv201", {})})}),
                            },
                        ),
                    },
                ),
            },
        )
    },
)


def reasons(rule, why):
    ans = bits[rule]
    for e in rule:
        ans |= why[e // 2]
    return ans


rules = sorted(labels) + sorted(initial)
bits = {r: 1 << i for i, r in enumerate(rules)}


def run(R):
    global adj, seen
    adj = defaultdict(list)
    seen = Counter()
    V = [31] * len(init)
    why = [0] * len(keys)
    for r in sorted(R):
        if len(r) == 2:
            v, k = r
            V[v] &= k
            V[v ^ 1] &= op[k]
            why[v // 2] |= bits[r]
        else:
            for k in r:
                adj[k // 2].append(r)
    u = check(V, adj, tree, why)
    if u is None:
        return None
    return {r for r in R if u & bits[r]}


def category(k):
    if len(k) < 6:
        return 0
    if k[2:4] == k[4:]:
        return 1
    return 3 if "3" in k else 2


def allnames(R):
    return {names[v & ~1] for r in R for v in (r if len(r) > 2 else r[:1])}


def stats(R):
    print(
        Counter(map(len, R)),
        Counter(map(category, allnames(R))),
        len(allnames(R)),
        flush=True,
    )


def minimize(R):
    import random

    random.seed(1)
    for cat in [3, 2, 1]:
        for k in sorted(allnames(R)):
            if category(k) != cat:
                continue
            S = {r for r in R if k not in allnames([r])}
            U = run(S)
            if U is not None:
                R = U
    tmp = sorted(R)
    random.shuffle(tmp)
    for r in sorted(tmp, key=lambda r: -len(r)):
        if r not in R:
            continue
        U = run(R - {r})
        if U is not None:
            R = U
    return R


def dump(R):
    stats(R)
    print("edges")
    for i in range(4):
        print(*sorted(k for k in allnames(R) if category(k) == i))
    for d in (2, 4, 3):
        print("size", d)
        for r in sorted(
            [r for r in R if len(r) == d], key=lambda r: labels.get(r, initial.get(r))
        ):
            print(labels.get(r, initial.get(r)), r[1] if d == 2 else "")


import pathlib

out = pathlib.Path(__file__).resolve().parent
ns = "RACatalog.S0N2.RA79.PageCover.Probe.Exclusion"


def write(file, dep, title, s):
    (out / (file + ".lean")).write_text(
        """/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
"""
        + "".join(f"public import Solution.Theory.RA79.{d}\n" for d in dep.split())
        + f"""
/-! # {title}

Generated by `generate_missed.py`. All inferences are checked by the Lean kernel.
-/

@[expose] public section
namespace {ns}
open Domain

{s.strip()}

end {ns}
"""
    )


R = sorted(minimize(run(set(rules))))
stats(R)
adj = defaultdict(list)


def ref(v):
    return ("(inv5 e." + names[v - 1] + ")") if v % 2 else "e." + names[v]


def rule(r):
    if len(r) == 2:
        return f"holds {r[1]} {ref(r[0])}"
    return (
        ("tri5 " if len(r) == 3 else "noMany5 ")
        + " ".join(map(ref, r))
        + (" = true" if len(r) == 3 else "")
    )


rid = {r: "h" + str(i) for i, r in enumerate(R)}
E = sorted(allnames(R))
fields = "structure Edges where\n" + "".join(f"  {k} : Fin 5\n" for k in E)
fields += "\nstructure Tests (e : Edges) : Prop where\n" + "".join(
    f"  {rid[r]} : {rule(r)}\n" for r in R
)
write("MissedEdges", "JointDomain", "The finite set of ordered colour tests", fields)
checks = {}


def permit_name(l, r):
    a = prop[l][r]
    key = (l, r, a)
    if key not in checks:
        checks[key] = "t" + str(len(checks))
    return checks[key]


def reverse(term, d, back=False):
    return f"({'b' if back else 'f'}{d} {term})"


def orient(h, v, d):
    return h if v % 2 == 0 else reverse(h, op[d])


def store(h, v, d):
    return h if v % 2 == 0 else reverse(h, d, True)


counter = 0


def solve(V, H, changes, tree, depth=0):
    pending = set(changes)
    lines = []
    end = None

    def give(h, v, d):
        global counter
        t = "a" + str(counter)
        counter += 1
        lines.append((t, store(h, v, d)))
        H[v // 2] = t
        V[v], V[v ^ 1] = d, op[d]

    def use(v):
        return orient(H.get(v // 2, f"(top {ref(v & ~1)})"), v, V[v])

    while pending and not end:
        for r in adj[pending.pop()]:
            f = "h." + rid[r]
            if len(r) == 3:
                i, j, k = r
                opts = [
                    (i, prop[V[k]][V[j ^ 1]]),
                    (j, prop[V[i ^ 1]][V[k]]),
                    (k, prop[V[i]][V[j]]),
                ]
            else:
                bad = [6, 24, 6, 6, 30]
                opts = [(t, 31 ^ mask) for t, mask in zip(r, bad) if V[t] & ~mask]
                if len(opts) > 1:
                    continue
                if not opts:
                    opts = [(r[0], 25)]
            for slot, (v, d) in enumerate(opts):
                a = V[v] & d
                if a == V[v]:
                    continue
                pos = slot if len(r) == 3 else r.index(v)
                if len(r) == 3:
                    left, right = [(k, j ^ 1), (i ^ 1, k), (i, j)][pos]
                    if prop[V[left]][V[right]] != d:
                        d = prop[V[left]][V[right]]
                        a = V[v] & d
                    ruleproof = [f"(Domain.left {f})", f"(Domain.right {f})", f][pos]
                    A, B = [
                        (use(k), reverse(use(j), V[j])),
                        (reverse(use(i), V[i]), use(k)),
                        (use(i), use(j)),
                    ][pos]
                    proof = (
                        f"(chain {permit_name(V[left], V[right])} {ruleproof} {A} {B})"
                    )
                else:
                    args = [
                        use(t)
                        if V[t] == mask
                        else f"(widen {mask} {use(t)} (by decide +kernel))"
                        for n, (t, mask) in enumerate(zip(r, bad))
                        if n != pos
                    ]
                    proof = f"(joint{pos} {f} {' '.join(args)})"
                if a != d:
                    proof = f"(meet {a} {use(v)} {proof} rfl)"
                give(proof, v, a)
                if a == 0:
                    end = "exact empty " + H[v // 2]
                    break
                pending.add(v // 2)
            if end:
                break
    if not end:
        assert tree
        v = keys[tree[0]]
        opts = tree[1] if len(tree) > 1 else {}
        end = f"refine Domain.split {use(v)} ?_ ?_ ?_ ?_ ?_"
        for n in range(5):
            if V[v] >> n & 1:
                A = V.copy()
                A[v] = 1 << n
                A[v ^ 1] = op[1 << n]
                s = f"p{depth}"
                sub = solve(A, {**H, v // 2: s}, [v // 2], opts.get(n), depth + 1)
                end += f"\n· intro _ {s}\n  " + sub.replace("\n", "\n  ")
            else:
                end += "\n· intro e; contradiction"
    import re

    need = set(re.findall(r"\ba\d+\b", end))
    for t, h in reversed(lines):
        if t in need:
            need.update(re.findall(r"\ba\d+\b", h))
            end = f"have {t} := {h}\n" + end
    return end


V = [31] * len(init)
H = {}
for r in R:
    if len(r) == 2:
        v, d = r
        V[v], V[v ^ 1] = d, op[d]
        H[v // 2] = store("h." + rid[r], v, d)
    else:
        for v in r:
            adj[v // 2].append(r)
trace = solve(V, H, adj, tree)
import re

used = set(re.findall(r"\bt\d+\b", trace))
s = "".join(
    f"private theorem {id} : permits {a} {b} {c} := by decide +kernel\n"
    for (a, b, c), id in checks.items()
    if id in used
)
for d in range(32):
    for prefix, method, x, y in [
        ("f", "turn", "x", "(inv5 x)"),
        ("b", "turnBack", "(inv5 x)", "x"),
    ]:
        if f"({prefix}{d} " in trace:
            s += f"private theorem {prefix}{d} {{x : Fin 5}} (h : holds {d} {x}) : holds {op[d]} {y} :=\n  {method} _ h (by decide +kernel)\n"
s += (
    "\nset_option linter.style.longLine false in\nset_option maxHeartbeats 8000000 in\n-- Check the finite derivation in a single declaration with shared intermediate results.\nset_option maxRecDepth 8192 in\ntheorem Tests.impossible {e : Edges} (h : Tests e) : False := by\n  "
    + trace.replace("\n", "\n  ")
)
write(
    "MissedConflict",
    "MissedEdges",
    "A 25-split contradiction from the ordered tests",
    s,
)
print(len(used), len(s), s.count("\n"), counter)


def app(z):
    idx = " ".join("ijkl"[int(i)] for i in z[1:])
    r = z[0]
    return (r + ".val" if r in "xym" else ("w.B" if r == "b" else "w." + r)) + " " + idx


def label(n):
    s, t = n[:2]
    size = 3 if s in "xym" else 4
    return (
        "".join(f"avg fun {i} ↦ " for i in "ijkl"[: int(max(n[2:])) + 1])
        + f"t.col ({app(s + n[2:size])}) ({app(t + n[size:])})"
    )


def arg(z, order="0123"):
    idx = " ".join("ijkl"[int(i)] if i in z else "_" for i in order)
    return f"(fun {idx} ↦ {app(z)})"


def term(r):
    if len(r) == 3:
        return "t.tri4 " + " ".join(arg(z) for z in labels[r].split())
    if len(r) == 5:
        positions, root = labels[r].split("@")
        a, d, b, _, z = positions.split()
        v = next(p for p, q in zip(a, d) if p != q)
        s = "0123".replace(str(int(v) + 1), "")
        p = s.replace(v, "")
        q = s.replace(root, "")
        return f"t.many{v}{s.index(root)} nr {arg(a, q)} {arg(b, q)} {arg(z, p)}"
    k, l = initial[r].split()
    if r[1] in [23, 15]:
        return f"outer{'Low' if l == 'x2' else 'High'} t w.{k[0].replace('b', 'B')}"
    if k[0] in "xym" and l[0] in "xym":
        p = k[0] + l[0]
        return "base2 (s := y) (r := x) t rfl" if p == "yx" else f"base{r[1]} t t.{p}"
    pairs = [
        "q01 y1",
        "y1 r01",
        "q01 y0",
        "r01 y0",
        "y1 v01",
        "v01 q01",
        "y1 u01",
        "u01 r01",
        "q01 b01",
        "b01 y0",
        "y0 c01",
        "c01 b01",
    ]
    w = ["qY", "Yr", "qy", "ry", "Yv", "vq", "Yu", "ur", "qB", "By", "yc", "cB"][
        pairs.index(initial[r])
    ]
    return f"witness{r[1]} w.{w}"


ss = """
open Filter
variable {X : Type*} {M : code.Rep X} {x y m : Probe M} {b : ℕ}
  (t : MissedTable x y m b) (w : Witnesses t)

noncomputable def samples : Edges where
""" + "".join(f"  {n} := {label(n)}\n" for n in E)
ss += """
set_option maxHeartbeats 8000000 in
-- Assemble the triangular and root constraints of the finite contradiction.
set_option maxRecDepth 8192 in
theorem realize (nr : ¬ ManyRootExtension M) : Tests (samples t w) where
"""
for r in R:
    p = term(r)
    ss += f"  {rid[r]} := by\n"
    if len(r) == 2:
        ss += (
            "    simp only [samples, ← avg_inv, ← t.flip]\n" if r[0] % 2 else ""
        ) + f"    exact {p}\n"
    else:
        triple = ", MissedTable.tripleAvg" if len(r) == 5 else ""
        ss += (
            f"    have g := {p}\n    simp only [MissedTable.quad{triple}, avg_const] at g\n    dsimp only [samples]\n    "
            + ("simp only [← avg_inv, ← t.flip]\n    " if any(v % 2 for v in r) else "")
            + "exact g\n"
        )
    if len(r) == 2:
        continue
write(
    "MissedRealize",
    "MissedEdges MissedBase ManyLimit",
    "Four ordered indices realize the finite tests",
    ss,
)
