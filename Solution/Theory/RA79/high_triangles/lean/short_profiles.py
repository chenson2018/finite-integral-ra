"""Lean certificates for the ten connected nontrivial path tables.

Each learned clause forbids a partial assignment on a single ordinary
profile p. A prescribed label at a coordinate implies a comparison with
a generic profile q of that class. For each legal pair of red witness
labels choose one more profile. All profiles, including the witnesses,
obey earlier clauses. No comparisons between witnesses are needed.

Ordinary regeneration uses only the standard library. Run with --search
and python-sat to refresh the proof hints.
"""
from itertools import product
from pathlib import Path
import sys
import json
import gzip

from compile_rup import trim

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "parallel"))
from short import tree, profiles, generic, comparisons, R, bad


def indices(mask):
    while mask:
        yield (mask & -mask).bit_length() - 1
        mask &= mask - 1


def candidate(j, x, *data):
    """Joint labels exclude even varying red targets in missed classes."""
    side, _, _, adj, comp = data
    if not generic(j, x, *data):
        return False
    return all(t == (side[q],) for q, t in enumerate(x)
               if q in comp[j] or (side[j] != side[q] and q not in adj[j]))


def demands(d):
    return [(a,b) for a,b in product(R,R) if (d,b,a) not in bad]


def learn(key):
    """Pick a short list of clauses by projection to one profile at a time."""
    data = tree(*key)
    rows = profiles(*data)
    groups = [sum(1 << i for i,x in enumerate(rows) if candidate(j,x,*data))
              for j in range(len(data[0]))]
    pairs = comparisons(rows)
    live = (1 << len(rows)) - 1
    labels = [(j,d) for j,b in enumerate(data[0]) for d in (1,-1,b)]
    bits = {t: sum(1 << i for i,x in enumerate(rows) if t[1] in x[t[0]]) for t in labels}
    literals = {(t,v): bits[t] if v else live ^ bits[t] for t in labels for v in (0,1)}
    clauses = []
    with_witness = False
    while True:
        for i, group in enumerate(groups):
            if not (group & live):
                return i, clauses
        blocked = {}
        for j,d in labels:
            targets = groups[j] & live
            mask = 0
            needs = demands(d) if with_witness else []
            for x in indices(live & bits[j,d]):
                for y in indices(targets & pairs[d][x]):
                    if all(pairs[a][x] & pairs[b][y] & live for a,b in needs):
                        break
                else:
                    mask |= 1 << x
            if mask:
                blocked[j,d] = mask
        if not blocked and not with_witness:
            with_witness = True
            continue
        if not blocked:
            raise ValueError("Surviving profiles")
        left = live
        for t,mask in sorted(blocked.items(), key=lambda x: -x[1].bit_count()):
            available = bits[t] & live
            avoid = available ^ mask
            hits = mask & left
            while hits:
                # Greedily isolate a subcube contained in the blocked rows.
                banned, good = avoid, hits
                cube = []
                while banned:
                    k,v = max(((u,v) for u,v in literals.items() if good & v and banned & ~v),
                              key=lambda p: (good & p[1]).bit_count() * (banned & ~p[1]).bit_count())
                    banned &= v
                    good &= v
                    cube.append(k)
                remove = available
                for u in reversed(cube):
                    other = available
                    for v in cube:
                        if v != u:
                            other &= literals[v]
                    if other & avoid:
                        remove &= literals[u]
                    else:
                        cube.remove(u)
                assert not (remove & avoid) and remove & hits
                clauses.append(([(t,1), *cube], with_witness))
                hits &= ~remove
                left &= ~remove
                if not all(e & left for e in groups):
                    break
            if not all(e & left for e in groups):
                break
        live = left
        with_witness = True


def search(roots):
    from pysat.solvers import Solver
    with Solver(name='glucose4', bootstrap_with=roots, with_proof=True) as s:
        if s.solve():
            raise ValueError("Unexpected model")
        return [[int(x) for x in line.split()[:-1]] for line in s.get_proof()
                if not line.startswith('d') and len(line.split()) > 1]


def code(d):
    return (1, -1, 2, -2).index(d)


def name(key):
    n, leaf, s = key
    return str(n) + ('X' if leaf else '') + ('R' if s == -1 else '')


def table(key):
    n, leaf, s = key
    return f'(short {n} {str(bool(leaf)).lower()} {str(s == 1).lower()})'


def cover(key, sign):
    side = tree(*key)[0]
    tags = [i for i, a in enumerate(side) if a == sign]
    who = 'Hi' if sign == 2 else 'Lo'
    text = f'private theorem cover{who} {{p : Profile (Fin {len(side)})}} (a : Allowed {table(key)} p)\n'
    text += '    (d : Label) (r : red d) :\n    '
    text += ''.join(f'd ∉ p {i} → ' for i in tags) + 'False := by\n'
    text += '  intro ' + ' '.join(f'n{i}' for i in tags) + '\n'
    text += f'  obtain ⟨i,t,h⟩ := a.cover d r {code(sign)} (by decide)\n'
    text += '  fin_cases i\n'
    for i,a in enumerate(side):
        text += f'  · exact n{i} h\n' if a == sign else '  · contradiction\n'
    return text + '\n'


class Test:
    def __init__(self, key):
        self.side, self.edges, self.sign, self.adj, self.comp = tree(*key)
        self.proofs = {}

    def add(self, proof, *clause):
        self.proofs[tuple(clause)] = proof

    def lit(self, p, i, d):
        return 1 + 4 * (len(self.side) * 'pqrsvw'.index(p) + i) + code(d)

    def local(self, p):
        def x(i, d):
            return self.lit(p, i, d)
        for i,s in enumerate(self.side):
            self.add(f'present a{p} {i}', x(i,1), x(i,-1), x(i,s))
        for s in (2,-2):
            for d in (1,-1):
                who = 'Hi' if s == 2 else 'Lo'
                self.add(f'cover{who} a{p} {code(d)} (by decide)',
                         *(x(i,d) for i,a in enumerate(self.side) if a == s))
        for i,j in self.edges:
            for d in R:
                self.add(f'sameSign a{p} {i} {j} {code(d)} (by decide) (by decide)',
                         -x(i,d), -x(j,d))
                if (i,j) in self.sign and self.sign[i,j] != d:
                    self.add(f'wrongSign a{p} {i} {j} {code(d)} {code(-d)} {code(-d)}'
                             + ' (by decide)' * 5, -x(i,d), -x(j,-d))
            neighbours = sorted(self.comp[i] | self.comp[j])
            for u,v in product(neighbours,repeat=2):
                self.add(f'blocked a{p} {i} {j} {u} {v} (by decide) (by decide) (by decide)',
                         -x(i,self.side[i]), -x(j,self.side[j]), -x(u,1), -x(v,-1))

    def generic(self,p,i):
        for j,s in enumerate(self.side):
            y = self.lit(p,j,s)
            if j in self.comp[i] or (self.side[i] != s and j not in self.adj[i]):
                for d in R:
                    self.add(f'g{p}.missing {j} (by decide) {code(d)} (by decide)', -self.lit(p,j,d))
            if j in self.comp[i]:
                self.add(f'unit (g{p}.comparable {j} (by decide))', y)
            if self.side[i] == s:
                continue
            if j in self.adj[i]:
                self.add(f'adjacent g{p} {j} (by decide) (by decide)', -y)
            else:
                self.add(f'absent g{p} {j} (by decide) (by decide)', y)
            if (i,j) in self.sign:
                d = self.sign[i,j]
                self.add(f'wrong g{p} {j} {code(d)} {code(-d)} (by decide) (by decide)',
                         -self.lit(p,j,-d))

    def edge(self,p,q,d):
        if d not in R:
            return ''
        text = ''
        for u,v,a in [(p,q,d),(q,p,-d)]:
            edge = f'e{p}{q}' if u == p else f'(h.reverse _ _ _ e{p}{q})'
            text += f'  have m{u}{v} := h.matching _ _ _ {edge}\n'
            for i,b in enumerate(self.side):
                proof = f'a{v} {code(a)} (by decide) m{u}{v} {i}'
                self.add(f'need {proof}', -self.lit(u,i,a), self.lit(v,i,b))
                self.add(f'either {proof}', -self.lit(u,i,-a), self.lit(v,i,b), self.lit(v,i,a))
        return text

    def prior(self, p, earlier):
        for i,(cube,_) in enumerate(earlier):
            clause = [(-1 if v else 1) * self.lit(p,j,d) for (j,d),v in cube]
            self.add(f'deny{i} h {p} l{p}', *clause)

    def close(self, key, cache, refresh):
        roots = list(self.proofs)
        if refresh:
            cache[key] = search(roots)
        used, lines = trim(roots, cache[key])
        terms = [self.proofs[roots[i]] for i in used]
        deps = {int(t.split()[0][4:]) for t in terms if t.startswith('deny')}
        text = ('  closeRup [\n    ' + ',\n    '.join(terms)
                + '] "\n' + '\n'.join(lines) + '"\n')
        return text, deps


def proof(key, index, rules, cache, refresh):
    cube, extra = rules[index]
    (j,d),_ = cube[0]
    args = ''.join(f'{code(c)} {"∈" if v else "∉"} p {i} → ' for (i,c),v in cube)
    intro = ' '.join(f't{a}' for a in range(len(cube)))
    out = f"""private theorem deny{index} {{live link}} (h : Realized {table(key)} live link) (p) (lp : p ∈ live) :
    {args}False := by
  intro {intro}
  have ap := h.allowed p lp
  obtain ⟨q,gq,epq⟩ := h.targets p lp {j} _ t0
  have lq := (h.ends _ _ _ epq).2
  have aq := h.allowed q lq
"""
    t = Test(key)
    for p in 'pq':
        t.local(p)
        t.prior(p,rules[:index])
    t.generic('q',j)
    for a,((i,c),v) in enumerate(cube):
        t.add(('unit ' if v else '') + f't{a}', (1 if v else -1) * t.lit('p',i,c))
    out += t.edge('p','q',d)
    if extra:
        for w,(a,b) in zip('rsvw',demands(d)):
            out += f"""  obtain ⟨{w},ep{w},eq{w}⟩ := h.demands _ _ _ epq {code(a)} {code(b)} (by decide)
  have l{w} := (h.ends _ _ _ ep{w}).2
  have a{w} := h.allowed {w} l{w}
"""
            t.local(w)
            t.prior(w,rules[:index])
            out += t.edge('p',w,a) + t.edge('q',w,b)
    text, deps = t.close(str(index), cache, refresh)
    # Keep only the witness branches used in the refutation.
    import re
    lines = out.splitlines()
    for n in reversed(range(len(lines))):
        line = lines[n]
        later = '\n'.join(lines[n+1:]) + '\n' + text
        if line.startswith('  have '):
            names = [line.split()[1]]
        elif line.startswith('  obtain '):
            names = line.split('⟨')[1].split('⟩')[0].split(',')
        else:
            continue
        if not any(re.search(r'\b' + var + r'\b',later) for var in names):
            del lines[n]
    return '\n'.join(lines) + '\n' + text, deps


def generate(key, cache, refresh):
    i,rules = learn(key)
    tag = name(key)
    header = f"""/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathProfileClauses
meta import Solution.Theory.RA79.ClauseProof

/-!
# Connected path profile test {tag}

Generated by `high_triangles/lean/short_profiles.py`.
The intermediate exclusions apply to every ordinary profile.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph.ProfileTable
open Checks

set_option linter.style.longLine false

"""
    root = Test(key)
    root.local('p')
    root.generic('p',i)
    root.prior('p',rules)
    text, pending = root.close("final", cache, refresh)
    end = f"""theorem fail{tag} : ¬ {table(key)}.possible := by
  rintro ⟨live,link,h⟩
  obtain ⟨p,lp,gp⟩ := h.generic {i}
  have ap := h.allowed p lp
{text}
end RACatalog.S0N2.RA79.PairSamples.CrossingGraph.ProfileTable
"""
    terms = {}
    while pending:
        j = max(pending)
        pending.remove(j)
        term, deps = proof(key,j,rules,cache,refresh)
        terms[j] = term
        pending.update(deps)
    print(tag, len(terms), len(rules), sum(map(len,terms.values())), flush=True)
    body = ''.join(terms[j] + '\n' for j in sorted(terms)) + end
    helpers = ''.join(cover(key, sign) for sign, lemma in ((2, 'coverHi'), (-2, 'coverLo'))
                      if lemma in body)
    return header + helpers + body


if __name__ == '__main__':
    store = HERE / 'lean' / 'short_profiles.json.gz'
    refresh = '--search' in sys.argv
    cache = {} if refresh else json.loads(gzip.decompress(store.read_bytes()))
    for n in range(5,9):
        for leaf in range(2 if n > 6 else 1):
            for s in ((1,-1) if n > 6 else (1,)):
                key = (n,leaf,s)
                (HERE.parent / f'PathShort{name(key)}.lean').write_text(
                    generate(key, cache.setdefault(name(key), {}), refresh))
    if refresh:
        store.write_bytes(gzip.compress(json.dumps(cache).encode(), mtime=0))
