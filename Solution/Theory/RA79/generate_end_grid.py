"""Generate EndGridConflict.lean and UnsignedGridConflict.lean.

Entries R(i,j) and slot(i,low,neg) are the fields of Grid. A(h,l,i)
is the colour from row i to the middle of the return from high h to low l.
Use colour masks with bit i representing label i. The only assumptions
about the matrix and the returns come from EndGrid.lean or UnsignedGrid.lean.
Every propagation uses an explicit implication checked by Lean.

Run this file with Python 3. The Lean build does not run the generator.
"""

import re
from collections import defaultdict, deque
from functools import lru_cache
from itertools import product
from pathlib import Path


def allowed(a, b, c):
    if a == 0:
        return b == c
    if b == 0:
        return a == c
    inv = (0, 2, 1, 4, 3)
    if c == 0:
        return inv[a] == b
    if max(a, b, c) < 3:
        return a == b == inv[c]
    return not (a == b == inv[c] and a >= 3)


I = range(5)
J = range(10)
K = range(12)


def R(i, j):
    return f"g.R {i} {j}"


def S(i, k, d):
    return f"g.slot {i} {str(bool(k)).lower()} {str(bool(d)).lower()}"


def A(h, l, i):
    return f"g.mid {h} {l} {i}"


Three = "(3 : Fin 5)"
init = {}
links = defaultdict(list)
turns = {}


def start(v, d, s):
    init[v] = (d, s)


def rule(arg, s, kind="tri", guard=None):
    for t in set(arg):
        links[t].append((arg, s, kind, guard))


def base():
    start(Three, 8, "three")
    for i in K:
        for j in J:
            x = R(i, j)
            k, u = divmod(j, 5)
            start(x, 14 + 8 * k, f"g.{'lo' if k else 'hi'} {i} {u}")
            for d in range(2):
                rule(
                    (x, S(i, k, d)),
                    f"g.{'mark' if i < 10 else 'weak'} {i} {S(i, k, d).split(' ', 2)[2]} {u}"
                    + (" (by decide)" if i < 10 else ""),
                    (d + 1, u, i >= 10),
                )
    for i in I:
        start(S(i, 0, 0), 1 << ((i + 1) % 5), f"single (g.first {i})")
        start(S(i, 0, 1), 1 << ((i + 2) % 5), f"single (g.second {i})")
        start(S(i + 5, 0, 0), 1 << ((i + 1) % 5), f"single (g.third {i})")
        for j in range(i):
            rule(
                (R(i + 5, j + 5), R(j + 5, i + 5)),
                f"g.separate {i} {j} (by decide)",
                "sep",
            )
    for i, j, k in product(K, J, J):
        if j != k:
            rule((R(i, j), R(j, k), R(i, k)), f"g.tr {i} {j} {k}")
    for j in J:
        rule((R(10, 11), R(11, j), R(10, j)), f"g.tr 10 11 {j}")
    for h, l in product(I, I):
        g = R(5 + l, h)
        turns[g] = []

        def add(t, s, g=g):
            turns[g].append((t, s, "tri", g))
            rule(t, s, "tri", g)

        for i in K:
            a = A(h, l, i)
            start(a, 30, f"g.midNZ {h} {l} {i}")
            add((R(i, h), Three, a), f"g.before {h} {l} {i}")
            add((a, Three, R(i, l + 5)), f"g.after {h} {l} {i}")
            for j in J:
                if i != j:
                    add((R(i, j), A(h, l, j), a), f"g.across {h} {l} {i} {j}")
        add((R(10, 11), A(h, l, 11), A(h, l, 10)), f"g.across {h} {l} 10 11")


@lru_cache(None)
def reduce(kind, masks, x):
    v = 0
    for a in product(*[[i for i in I if m >> i & 1] for m in masks]):
        if kind == "tri":
            ok = allowed(*a)
        elif kind == "sep":
            ok = any(i in (1, 2) for i in a)
        elif kind == "eq":
            ok = a[0] == a[1]
        elif kind == "ne":
            ok = a[0] != a[1]
        elif kind[0] == "edge":
            ok = a[0] != kind[1] or a[1] != a[2]
        elif kind[0] == "force":
            ok = a != (kind[1], 3, 4, kind[2])
        elif kind[2]:
            ok = (a[0] != kind[0] or a[1] == kind[1]) and (
                a[1] != kind[1] or a[0] in (1, 2)
            )
        else:
            ok = (a[0] == kind[0]) == (a[1] == kind[1])
        if ok:
            v |= 1 << a[x]
    return v


certs = {}


def lemma(t, masks, i, d):
    key = (t, masks, i, d)
    if key not in certs:
        certs[key] = f"check{len(certs)}"
    return certs[key]


serial = 0


def solve(c, q, H, depth=0, slot=S):
    global serial
    lines = []

    def use(v):
        return H.get(v, f"(top ({v}))")

    def finish(end):
        need = set(re.findall(r"\ba[0-9]+\b", end))
        keep = []
        for v, stmt in reversed(lines):
            if v in need:
                need.update(re.findall(r"\ba[0-9]+\b", stmt))
                keep.append(f"have {v} := {stmt}\n")
        return "".join(reversed(keep)) + end

    todo = deque(q)

    def put(v, d):
        if v in turns and (c.get(v, 31) & 25) and not (d & 25):
            todo.extend([v])
        c[v] = d
        todo.append(v)

    while todo:
        x = todo.popleft()
        for args, s, t, g in links[x] + (turns.get(x, [])):
            if g and c.get(g, 31) & 25:
                continue
            for i, v in enumerate(args):
                masks = tuple(
                    c.get(z, 31) if j != i else 31 for j, z in enumerate(args)
                )
                u = reduce(t, masks, i)
                d = c.get(v, 31) & u
                if d == c.get(v, 31):
                    continue
                cond = s
                if g:
                    h = use(g)
                    if c[g] != 6:
                        h = f"(widen 6 {h} (by decide +kernel))"
                    cond += " " + h
                inputs = " ".join(use(z) for j, z in enumerate(args) if i != j)
                why = f"({lemma(t, masks, i, u)} ({cond}) {inputs})"
                if d != u:
                    why = f"(meet {d} {use(v)} {why} rfl)"
                serial += 1
                H[v] = f"a{serial}"
                lines.append((H[v], why))
                if not d:
                    return finish("exact empty " + H[v])
                put(v, d)
    opts = [slot(i, k, d) for i, k, d in product(range(5, 10), range(2), range(2))] + [
        slot(i, 1, d) for i, d in product(I, range(2))
    ]
    opts = [v for v in opts if c.get(v, 31).bit_count() > 1]
    if not opts:
        opts = [
            slot(i, k, d)
            for i, k, d in product((10, 11), range(2), range(2))
            if c.get(slot(i, k, d), 31).bit_count() > 1
        ]
    if not opts and slot == S:
        opts = [
            A(h, l, i)
            for h, l, i in product(I, I, J)
            if not c[R(l + 5, h)] & 25 and c[A(h, l, i)].bit_count() > 1
        ]
    assert opts
    v = min(opts, key=lambda v: c.get(v, 31).bit_count())
    end = f"refine Domain.split {use(v)} ?_ ?_ ?_ ?_ ?_"
    for j in I:
        if c.get(v, 31) >> j & 1:
            h = f"p{depth}"
            sub = solve({**c, v: 1 << j}, [v], {**H, v: h}, depth + 1, slot)
            end += f"\n· intro _ {h}\n  " + sub.replace("\n", "\n  ")
        else:
            end += "\n· intro e; contradiction"
    return finish(end)


def proof(delta, edge):
    c = {v: d for v, (d, s) in init.items()}
    H = {v: "(" + s + ")" for v, (d, s) in init.items()}
    for v, d, h in [
        (S(10, 0, 0), 1, "first"),
        (S(11, 0, 0), delta, "last"),
        (R(10, 11), edge, "label"),
    ]:
        c[v] = d
        H[v] = h
    text = solve(c, c, H)
    return (
        f"""set_option maxHeartbeats 8000000 in
-- Each of the two forbidden edges requires an entire tree of finite case splits.
private theorem conflict{edge} (g : Grid) (first : holds 1 (g.slot 10 false false))
    (last : holds {delta} (g.slot 11 false false)) (label : holds {edge} (g.R 10 11)) :
    False := by
  """
        + text.replace("\n", "\n  ")
        + "\n\n"
    )


def test(name, t, masks, i, d):
    vs = "xyzw"[: len(masks)]
    if t == "tri":
        p = "tri5 x y z = true"
    elif t == "sep":
        p = "holds 6 x ∨ holds 6 y"
    elif t == "eq":
        p = "x = y"
    elif t == "ne":
        p = "x ≠ y"
    elif t[0] == "edge":
        p = f"x = {t[1]} → y ≠ z"
    elif t[0] == "force":
        p = f"x = {t[1]} → y = 3 → z = 4 → w ≠ {t[2]}"
    elif t[2]:
        p = f"(x = {t[0]} → y = {t[1]}) ∧ (y = {t[1]} → holds 6 x)"
    else:
        p = f"x = {t[0]} ↔ y = {t[1]}"
    rest = " → ".join(f"holds {m} {vs[j]}" for j, m in enumerate(masks) if j != i)
    return f"""private theorem {name} : ∀ {" ".join(vs)} : Fin 5,
    ({p}) → {rest} → holds {d} {vs[i]} := by decide +kernel
"""


def generate(prooftext):
    names = set(re.findall(r"\bcheck[0-9]+\b", prooftext))
    tests = ""
    for key, n in certs.items():
        if n in names:
            tests += test(n, *key)
            prooftext = prooftext.replace(
                "(" + n + " (", "(" + n + " " + "_ " * len(key[1]) + "("
            )
    return tests + "\n" + prooftext


header = """/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndGrid

/-! # Ruling out three differences on the cyclic numbering

Generated by `generate_end_grid.py`. Lean checks the five-colour implications,
the choice of every split and all inferences from the grid hypotheses.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndColumn.Grid
open PageCover.Probe Domain

set_option linter.style.longLine false

"""
footer = """theorem forbidden (g : Grid) (zero : g.slot 10 false false = 0)
    (bad : (g.R 10 11 = 1 ∧ g.slot 11 false false = 4) ∨
      (g.R 10 11 = 3 ∧ (g.slot 11 false false = 1 ∨ g.slot 11 false false = 2))) : False := by
  rcases bad with ⟨e,t⟩|⟨e,t⟩
  · exact conflict2 g (single zero) (single t) (single e)
  apply conflict8 g (single zero) _ (single e)
  rcases t with h|h <;> rw [h] <;> decide

end RACatalog.S0N2.RA79.EndColumn.Grid
"""


def bit(n):
    return str(bool(n)).lower()


def row(i):
    if i == 10:
        return "(g.W 0)"
    if i == 11:
        return "g.z"
    if i >= 12:
        return f"(g.W {i - 11})"
    return f"(g.P {bit(i // 5)} {i % 5})"


def label(i, j):
    return f"g.R {row(i)} {row(j)}"


def target(i, k, d):
    return f"g.slot {row(i)} {bit(k)} {bit(d)}"


def unsigned():
    one = "(1 : Fin 5)"
    start(Three, 8, "three")
    start(one, 2, "one")
    for i, j in product(K, J):
        k, u = divmod(j, 5)
        x = label(i, j)
        start(x, 14 + 8 * k, f"g.{'lo' if k else 'hi'} {row(i)} {u}")
        for d in range(2):
            rule(
                (x, target(i, k, d)),
                f"g.mark {row(i)} {bit(k)} {bit(d)} {u}",
                (d + 1, u, True),
            )
    for i in I:
        start(target(i, 0, 0), 1 << ((i + 1) % 5), f"single (g.first {i})")
        start(target(i, 0, 1), 1 << ((i + 2) % 5), f"single (g.second {i})")
        start(target(i + 5, 0, 0), 1 << i, f"single (g.third {i})")
        for j in range(i):
            rule(
                (label(i + 5, j + 5), label(j + 5, i + 5)),
                f"g.separate {i} {j} (by decide)",
                "sep",
            )
    for i, j, k, d in product(J, J, range(2), range(2)):
        if i // 5 == j // 5 and i < j:
            rule(
                (target(i, k, d), target(j, k, d)),
                f"g.inj {bit(i // 5)} {i % 5} {j % 5} {bit(k)} {bit(d)} (by decide)",
                "ne",
            )
    for i, j, k, d in product(K, J, range(2), range(2)):
        e, u = divmod(j, 5)
        for b, c in [(d, d), (d, 1 - d), (1 - d, 1 - d)]:
            rule(
                (target(i, e, d), target(i, k, b), target(j, k, c)),
                f"g.edge {row(i)} {bit(e)} {bit(d)} {u} {bit(k)} {bit(b)} {bit(c)} (by decide)",
                ("edge", u),
            )
    for k in range(2):
        for b, c in [(0, 0), (0, 1), (1, 1)]:
            rule(
                (target(11, k, b), target(0, k, c)),
                f"g.avoid {bit(k)} {bit(b)} {bit(c)} (by decide)",
                "ne",
            )
    for h in I:
        w = 10 if h == 0 else 11 + h
        rule((one, label(0, w), label(11, w)), f"g.red {h}")
        rule((Three, label(6, w), label(11, w)), f"g.blue {h}")
        for i in K:
            a = label(i, w)
            start(a, 30, f"g.nz {h} {row(i)}")
            rule((label(i, h), Three, a), f"g.before {h} {row(i)}")
            rule((a, Three, label(i, h + 5)), f"g.after {h} {row(i)}")
            for j, d in product(J, range(2)):
                e, u = divmod(j, 5)
                rule(
                    (target(i, e, d), label(j, h), label(j, h + 5), a),
                    f"g.force {row(i)} {bit(e)} {bit(d)} {u} {h}",
                    ("force", u, d + 1),
                )
    for i, j, k in product(K, range(11), list(range(11)) + list(range(12, 16))):
        rule(
            (label(i, j), label(j, k), label(i, k)), f"g.tr {row(i)} {row(j)} {row(k)}"
        )


def coincidence(low):
    i, k = (5, 0) if low else (0, 1)
    x, y = target(i, k, 0), target(i, k, 1)
    rule((x, y), "same", "eq")
    c = {v: d for v, (d, s) in init.items()}
    H = {v: "(" + s + ")" for v, (d, s) in init.items()}
    text = solve(c, c, H, slot=target)
    return (
        f"""set_option maxHeartbeats 8000000 in
-- Each direction checks an entire tree of case splits.
theorem {"fromLow" if low else "fromHigh"} {{T : Type*}} (g : Grid T) :
    {x} ≠ {y} := by
  intro same
  """
        + text.replace("\n", "\n  ")
        + "\n\n"
    )


def reset():
    global serial
    serial = 0
    certs.clear()
    links.clear()
    init.clear()
    turns.clear()


unsigned_header = (
    header.replace("RA79.EndGrid", "RA79.UnsignedGrid")
    .replace("EndColumn.Grid", "UnsignedEnd.Grid")
    .replace(
        "Ruling out three differences on the cyclic numbering",
        "Excluding a coincidence of mixed targets",
    )
)
unsigned_header += """
open EndColumn.Grid (three single)

-- A four-variable implication also uses four nested decidable quantifiers.
set_option synthInstance.maxSize 512

private theorem one : holds 2 (1 : Fin 5) := by decide

"""


if __name__ == "__main__":
    base()
    Path(__file__).with_name("EndGridConflict.lean").write_text(
        header + generate(proof(16, 2) + proof(6, 8)) + footer
    )
    reset()
    unsigned()
    low = coincidence(True)
    # Start the other contradiction with no coincidence assumed at the low end.
    links.clear()
    unsigned()
    high = coincidence(False)
    Path(__file__).with_name("UnsignedGridConflict.lean").write_text(
        unsigned_header
        + generate(low + high)
        + "end RACatalog.S0N2.RA79.UnsignedEnd.Grid\n"
    )
