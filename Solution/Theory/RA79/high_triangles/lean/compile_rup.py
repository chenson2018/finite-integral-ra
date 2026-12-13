"""Turn unit-propagation traces into terms for the Lean kernel.

Clause numbers, proof hints and the mapping of roots to Lean terms are
untrusted. The Lean elaborator builds a proof using the actual types of
the supplied root proofs. The output has no solver dependency.
"""
from collections import defaultdict, deque


def trim(roots, hints):
    """Trace just the part of propagation leading to each contradiction."""
    watch = defaultdict(list)
    units = []
    clauses, traces = [], []

    def insert(row, trace=None):
        n = len(clauses)
        clauses.append(row)
        traces.append(trace)
        if len(row) == 1:
            units.append((n, 0))
        elif row:
            for j in range(2):
                watch[-row[j]].append([n, j, 1-j])

    def derive(learned):
        known = {-v: None for v in learned}
        queue = deque(known)
        conflict = None

        def force(i, j):
            nonlocal conflict
            x = clauses[i][j]
            if -x in known:
                conflict = i
            elif x not in known:
                known[x] = (i, j)
                queue.append(x)

        for i, j in units:
            force(i, j)
            if conflict is not None:
                break
        while queue and conflict is None:
            x = queue.popleft()
            waiting = watch[x]
            t = 0
            while t < len(waiting):
                i, j, k = waiting[t]
                row = clauses[i]
                if row[k] not in known:
                    for u, other in enumerate(row):
                        if u != k and -other not in known:
                            for a in watch[-row[k]]:
                                if a[0] == i and a[1] == k:
                                    a[2] = u
                                    break
                            else:
                                raise ValueError("lost watch")
                            watch[-other].append([i, u, k])
                            waiting[t] = waiting[-1]
                            waiting.pop()
                            break
                    else:
                        force(i, k)
                        if conflict is not None:
                            break
                        t += 1
                    continue
                t += 1
        if conflict is None:
            raise ValueError("missing propagation conflict")
        used = set()
        trace = []
        todo = [(conflict, len(clauses[conflict]), False)]
        while todo:
            i, j, ready = todo.pop()
            if i in used:
                continue
            if ready:
                used.add(i)
                trace.append((i, j))
                continue
            todo.append((i, j, True))
            for k, v in enumerate(clauses[i]):
                if k != j and known[-v] is not None:
                    todo.append((*known[-v], False))
        return trace

    for c in roots:
        insert(c)
    for c in [*hints, []]:
        insert(c, derive(c))
    live = {len(clauses)-1}
    for i in reversed(range(len(roots), len(clauses))):
        if i in live:
            live.update(j for j, _ in traces[i])
    index = {i: j for j, i in enumerate(sorted(live))}
    lines = []
    for i in index:
        row = list(clauses[i])
        if traces[i]:
            row += [0]
            for j, k in traces[i]:
                row.extend([index[j], k])
        lines.append(" ".join(map(str, row)))
    return [i for i in index if i < len(roots)], lines


def emit(roots, hints, proof):
    indices, lines = trim(roots, hints)
    terms = [proof(i, tuple(roots[i])) for i in indices]
    return ("  closeRup [\n    " + ",\n    ".join(terms)
            + '] "\n' + "\n".join(lines) + '"\n')
