"""Reproduce the generated dependencies of Nonrepresentable in a fresh directory."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ('sampling', 'late', 'double', 'parallel_target', 'separated',
           'next_direct', 'transfer_proofs', 'partner_proofs', 'hidden_partners',
           'hidden_exclude', 'one_way', 'parallel_six', 'path_proofs', 'directed',
           'directed_ten', 'hexagon_proofs', 'hexagon_points', 'hexagon_external',
           'hex_table', 'hexagon_allowed', 'hexagon_elimination',
           'parallel_lengths', 'two_tree_proofs', 'isolated_three',
           'short_profiles', 'short_cells', 'island_proofs', 'paired_cells',
           'long_cells', 'isolated_many')


def dependencies():
    pending = ['Nonrepresentable']
    seen = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        source = (ROOT / (name + '.lean')).read_text()
        if 'closeRup [' in source or name == 'HexagonDeletion':
            yield name + '.lean'
        pending.extend(re.findall(r'^.*import Solution\.Theory\.RA79\.(\w+)$',
                                  source, re.MULTILINE))


def check(tmp, inputs):
    here = tmp / 'high_triangles' / 'lean'
    shutil.copytree(ROOT / 'high_triangles', here.parent,
                    ignore=shutil.ignore_patterns('__pycache__', '*.json.gz'))
    for path in inputs.rglob('*.json.gz'):
        target = here.parent / path.relative_to(inputs)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, target)

    def run(script):
        subprocess.run([sys.executable, '-B', script + '.py'], cwd=here, check=True)

    with ThreadPoolExecutor(3) as pool:
        list(pool.map(run, SCRIPTS))
    generated = {p.name for p in tmp.glob('*.lean')}
    required = set(dependencies())
    if generated != required:
        raise SystemExit(f'Missing {required - generated}, extra {generated - required}')
    for name in sorted(required):
        if (ROOT / name).read_bytes() != (tmp / name).read_bytes():
            raise SystemExit(f'Difference in {name}')
    print(f'Reproduced {len(required)} Lean modules for Nonrepresentable.')


if __name__ == '__main__':
    if len(sys.argv) != 2 or not Path(sys.argv[1]).is_dir():
        raise SystemExit('Expected the input directory produced by certgen ra79 --out')
    with tempfile.TemporaryDirectory() as temp:
        check(Path(temp), Path(sys.argv[1]))
