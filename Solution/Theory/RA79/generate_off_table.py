"""Generate the kernel-checked finite certificates of OffTable.lean.

From this directory, run

    python3 generate_off_table.py > OffTableData.lean

Only the standard library and the adjacent singleton_rainbow.py are needed.
The checker verifies every deletion. Neither completeness of the search nor
minimality of the traces is needed for soundness.
"""
from itertools import product

from singleton_rainbow import DIVERSITY, LABELS, REQUIRED, allowed, base


def close(size, original):
    """Record a failed witness product for each edge dropped in each round."""
    graph = set(original)
    dead = {}
    while True:
        masks = [[0] * 5 for _ in range(size)]
        for i, j, d in graph:
            masks[i][d] |= 1 << j
        dropped = {}
        for i, j, d in sorted(graph):
            for a, b in REQUIRED[d]:
                if not masks[i][a] & masks[j][b]:
                    dropped[i, j, d] = a, b
                    break
        if not dropped:
            return graph, dead
        dead.update(dropped)
        graph.difference_update(dropped)


def trace(size, original, dead, todo):
    """Work backwards from needed deletions to their prerequisites.

    For each possible witness, at least one of its two incident edges
    was already absent. Include a reason for one such absence.
    """
    order = {edge: k for k, edge in enumerate(dead)}
    seen = set()
    while todo:
        edge = todo.pop()
        if edge in seen:
            continue
        seen.add(edge)
        i, j, d = edge
        a, b = dead[edge]
        for k in range(size):
            pair = [(i, k, a), (j, k, b)]
            if not all(v in original for v in pair):
                continue
            if any(v in seen and order[v] < order[edge] for v in pair):
                continue
            todo.append(min((v for v in pair if v in dead), key=order.get))
    return {v: reason for v, reason in dead.items() if v in seen}


def expand(size, graph, targets, sources):
    """Refine by the outgoing label from a fixed anchor."""
    return {
        (i, j, d) for i in sources for j in targets for d in LABELS
        if (i % size, j % size, d) in graph and allowed(i // size, d, j // size)
    }


def jobs(graph, wall):
    """Use each endpoint as anchor until every wall edge loses a loop."""
    candidates = {(i, j) for i, j, d in graph if i in wall and j in wall and d == 1}
    result = {}
    for p in sorted({v for pair in candidates for v in pair}):
        if not any(p in pair for pair in candidates):
            continue
        refined = sorted(95*d + j for i, j, d in graph if i == p)
        original = expand(95, graph, refined, refined)
        _, dead = close(475, original)
        todo = []
        for u in refined:
            d, j = divmod(u, 95)
            pair = (p, j) if d == 1 else (j, p)
            if d in (1, 2) and pair in candidates and (u, u, 0) in dead:
                todo.append((u, u, 0))
                candidates.remove(pair)
        if todo:
            result[p] = trace(475, original, dead, todo)
    if candidates:
        raise ValueError(candidates)
    return result


def dependencies(original, dead, targets, wall, extra):
    """Retain the first-stage deletions used in any second-stage job."""
    needed = [u for u in dead if u[2] == 1 and u[0] in wall and u[1] in wall]
    order = {edge: k for k, edge in enumerate(dead)}
    for p, kills in extra.items():
        removed = set()
        for (i, j, d), (a, b) in kills.items():
            for y in LABELS:
                if not allowed(i // 95, a, y) or not allowed(j // 95, b, y):
                    continue
                for z in targets:
                    u = z + 95*y
                    if (i, u, a) in removed or (j, u, b) in removed:
                        continue
                    # A witness of type u needs all three edges to z.
                    edges = [(p, z, y), (i % 95, z, a), (j % 95, z, b)]
                    if all(v in original for v in edges):
                        needed.append(min((v for v in edges if v in dead), key=order.get))
            removed.add((i, j, d))
    return trace(95, original, dead, needed)


def group(rows, edges, bucket):
    # Type zero is exceptional. Combine its possible rows into one type.
    exceptional = [i for i in rows if max(2, rows[i][2]) == bucket]
    types = [(None, 3)] + [
        (i, c) for i, row in rows.items() for c in range(3) if row[c] > 2
    ]
    initial = {
        (i, j, d)
        for i, (r, c) in enumerate(types) for j, (s, b) in enumerate(types)
        for d in LABELS if (d or i == j) and (d not in (1, 2) or c != b)
        and ((i and j and (r, s, d) in edges)
             or (i and not j and any((r, e, d) in edges for e in exceptional))
             or (not i and j and any((e, s, d) in edges for e in exceptional))
             or (not i and not j and not d))
    }
    targets = sorted(19*d + j for i, j, d in initial if not i)
    original = expand(19, initial, targets, targets)
    graph, dead = close(95, original)
    wall = {i for i in targets if i and rows[types[i % 19][0]][2] < 3}
    extra = jobs(graph, wall)
    dead = dependencies(original, dead, targets, wall, extra)
    # Lean's expansion keeps even impossible source types. Only targets
    # can serve as witnesses, so these extra edges do not affect deletions.
    full = expand(19, initial, targets, range(95))
    return initial, dead, full - dead.keys(), extra


def pack(n, graph):
    return hex(sum(1 << (n * (5*i + d) + j) for i, j, d in graph))


def stream(dead):
    z = 0
    for (i, j, d), (a, b) in dead.items():
        z = (z << 27) + i + (j << 9) + (d << 18) + (a << 21) + (b << 24)
    return len(dead), hex(z)


def stage(n, name, initial, dead, final):
    count, data = stream(dead)
    print(f'def {name} : Graph := packed {n} {pack(n, final)}')
    print(f'def {name}Trace := play {n} ({initial}) 0 {count} {data}')
    print(f'theorem {name}Ok : same {n} (restrict {n} ({initial}) {name}Trace) '
          f'{name} = true := by decide +kernel\n')


def main():
    rows, edges = base()
    all_rows = [
        (h, l, w) for h, l, w in product((1, 2, 3), (1, 2, 4), DIVERSITY)
        if allowed(h, 2, l) and allowed(h, 3, w) and allowed(w, 3, l)
    ]
    graph = {
        (i, j, d) for i, x in enumerate(all_rows) for j, y in enumerate(all_rows)
        for d in LABELS if all(allowed(d, b, a) for a, b in zip(x, y))
    }
    print(HEADER)
    print('def first : Graph := packed 18 ' + pack(18, graph))
    stage(18, 'stable', 'first', close(18, graph)[1], edges)
    for a in (2, 3, 4):
        initial, dead, final, extra = group(rows, edges, a)
        print(f'def base{a} : Graph := packed 19 {pack(19, initial)}')
        stage(95, f'mid{a}', f'expand 19 base{a} 0', dead, final)
        for p, kills in extra.items():
            count, data = stream(kills)
            print(f'def trace{a}_{p} : ℕ × ℕ := ({count},{data})')
        print(f'def kills{a} (i : ℕ) :=')
        for p in extra:
            print(f'  if i == {p} then trace{a}_{p} else')
        print('  (0,0)')
        print(f'theorem clear{a} : clean mid{a} (execute mid{a} kills{a}) = true '
              ':= by decide +kernel\n')
    print('end RACatalog.S0N2.RA79.OffTable')


HEADER = """/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OffTableCheck

/-! # Finite certificates for three distinct colours in a return

Generated by `generate_off_table.py`.

Packed graphs store n bits per (source, label) in slot order. The initial
18 types are outgoing rows. The next 19 types distinguish the exception
(type zero) and record ordinary rows with colours. Cases 2, 3 and 4
group the exceptional rows according to the middle entry, merging 1 and 2.
Expand first by the label from the exception and then by the label from
a chosen endpoint of an ordinary wall edge. The final jobs prove missing
loops. Each trace uses the 27-bit records of `play`, first record highest.
The checker validates the deletions independently of their selection. -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OffTable

def packed (n u : ℕ) : Graph := fun i d ↦ (u >>> slot n i d) &&& ((1 <<< n)-1)
def same (n : ℕ) (g h : Graph) :=
  (List.range n).all fun i ↦ (List.range 5).all fun d ↦ g i d == h i d
set_option maxRecDepth 8000
set_option Elab.async false
-- Each graph and deletion stream is one hexadecimal literal.
set_option linter.style.longLine false

def wall (i : ℕ) := [1,6,9,12,15,16,17,18].contains (i%19)

def execute (g : Graph) (jobs : ℕ → ℕ × ℕ) (p : ℕ) :=
  play 475 (expand 95 g p) 0 (jobs p).1 (jobs p).2

def absent (kills : ℕ → ℕ) (i j d : ℕ) :=
  (kills i).testBit (slot 475 (95*d+j) 0 + (95*d+j))

def clean (g : Graph) (kills : ℕ → ℕ) :=
  (List.range 95).all fun i ↦ !wall i || !(g i 0).testBit i || (List.range 95).all fun j ↦
    !wall j || !(g i 1).testBit j || absent kills i j 1 || absent kills j i 2
"""


if __name__ == "__main__":
    main()
