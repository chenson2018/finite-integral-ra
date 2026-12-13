"""Optional search for the directed path and ten-cycle proof hints.

Run with `lake env python3 -B directed_search.py` from this directory.
CaDiCaL 3.0.1 from the Lean toolchain is used only to find deductions.
Both Lean generators use the supplied hints without invoking the solver.
"""
import gzip
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import directed
import directed_ten


def core(formula):
    """Keep input clauses and deductions reached from the empty clause."""
    with TemporaryDirectory() as tmp:
        source, proof = Path(tmp) / 'input.cnf', Path(tmp) / 'proof.lrat'
        with source.open('w') as f:
            size = max(abs(x) for clause in formula for x in clause)
            f.write(f'p cnf {size} {len(formula)}\n')
            for clause in formula:
                f.write(' '.join(map(str, clause)) + ' 0\n')
        p = subprocess.run(['cadical','-q','--lrat','--no-binary','--plain',source,proof],
                           stdout=subprocess.DEVNULL)
        if p.returncode != 20:
            raise RuntimeError('Expected a contradiction from CaDiCaL')
        lines = {}
        with proof.open() as f:
            for line in f:
                if 'd' in line:
                    continue
                i,*values = map(int,line.split())
                n = values.index(0)
                clauses = values[n+1:-1]
                if any(j <= 0 for j in clauses):
                    raise ValueError('Expected reverse unit propagation')
                lines[i] = values[:n], clauses
    live = {max(lines)}
    for i in reversed(lines):
        if i in live:
            live.update(lines[i][1])
    inputs = [i-1 for i in sorted(live) if i <= len(formula)]
    hints = [c for i,(c,_) in lines.items() if i in live and c]
    return inputs, hints


def search(kind, formula, passes):
    indices = list(range(len(formula)))
    for _ in range(passes):
        used, hints = core([formula[i] for i in indices])
        indices = [indices[i] for i in used]
    out = Path(__file__).with_name(f'directed_{kind}.json.gz')
    data = json.dumps([indices,hints],separators=(',',':')).encode()
    out.write_bytes(gzip.compress(data,mtime=0))
    print(kind, len(formula), len(indices), len(hints))


if __name__ == '__main__':
    search('path11', directed.path11_formula()[1], 6)
    search('ten', directed_ten.problem()[0], 2)
