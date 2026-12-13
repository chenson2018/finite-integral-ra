"""Expose the existing RA79 clause enumerators to certgen, in their original order."""
import gzip
import importlib
import io
import json
from pathlib import Path
import random
import sys


class Dimacs:
    """Stream the large instances to disk without retaining millions of lists."""
    def __init__(self, out):
        self.out = out
        self.count = self.bound = 0
        out.write(' ' * 48 + '\n')

    def append(self, row):
        self.count += 1
        self.bound = max(self.bound, max(map(abs, row)))
        self.out.write(' '.join(map(str, row)) + ' 0\n')

    def add(self, *row):
        self.append(row)

    def finish(self):
        self.out.seek(0)
        self.out.write(f'p cnf {self.bound} {self.count}')


def formula(name, key, use, sink):
    if name == 'nosquare':
        name = 'paths'
    if name in ('paths', 'lengths', 'islands'):
        source = importlib.import_module(name)
        case = int(key) if name == 'lengths' else key
        sides, _, _, witnesses, _ = source.setup(case)
        source.problem(case, sink, use)
        return len(sides), len(witnesses)
    if name == 'two_trees':
        import two_trees
        _, n = two_trees.problem(key, sink, use)
        return n, None
    if name == 'double_miss':
        import double_miss
        return double_miss.problem(sink.add, use)
    if name in ('nohex', 'partners'):
        importlib.import_module(name).problem(int(key), sink.add)
        return
    if name == 'directed_path11':
        import directed
        rows = directed.path11_formula()[1]
    elif name == 'certcycle8':
        import directed
        rows = directed.cycle8_formula()[1]
    elif name == 'directed_ten':
        import directed_ten
        rows = directed_ten.problem()[0]
    elif name == 'isolated_three':
        import isolated_three
        rows = isolated_three.setup().proofs
    elif name == 'hex_table':
        import hex_table
        rows = hex_table.formula(key)
    elif name in ('hexagon', 'hexextra'):
        rows = importlib.import_module(name).problem(int(key))
    elif name == 'transfer':
        import transfer
        rows = transfer.problem(key)
    elif name == 'positive':
        import positive
        rows = positive.problem()
    elif name == 'isolated':
        import isolated_many
        rows = isolated_many.generate(int(key), roots_only=True)
    else:
        raise ValueError(name)
    for row in rows:
        sink.append(row)


def glucose(roots, solver='glucose4'):
    from pysat.solvers import Solver
    with Solver(name=solver, bootstrap_with=roots, with_proof=True) as s:
        if s.solve():
            raise ValueError('Unexpected satisfying assignment')
        return [list(map(int, line.split()[:-1])) for line in s.get_proof()
                if not line.startswith('d') and len(line.split()) > 1]


def hints(name, key, solver):
    if name == 'short_profiles':
        import short_profiles as profiles
        cache = {}
        for case in profiles.cases():
            profiles.generate(case, cache.setdefault(profiles.name(case), {}), glucose)
        return cache
    if name == 'next_direct':
        import next_direct as direct
        (rows, _), data = direct.info(direct.test, -2)
        return glucose(rows + list(direct.extra(data, bool(int(key)))), solver)
    source = importlib.import_module(name)
    roots = source.problem() if name == 'six' else source.problem(int(key))
    return glucose(roots, solver)


def units(roots):
    # The emitted proof of ShortCell54 depends on the iteration order of
    # the original CPython set of forced literals, including collisions.
    known = set()
    while True:
        before = len(known)
        for clause in roots:
            if not any(x in known for x in clause):
                unknown = [x for x in clause if -x not in known]
                if len(unknown) == 1:
                    known.add(unknown[0])
        if len(known) == before:
            given = {row[0] for row in roots if len(row) == 1}
            return [[x] for x in known if x not in given]


def archive(stem):
    # Preserve the original JSON spacing and gzip headers for byte comparison.
    # Nine archives were written through a text stream with a filename and
    # timestamp. The others used gzip.compress with mtime=0.
    headers = {
        'parallel/cycles/certcycle8': ('certcycle8', 1797152655),
        'parallel/lengths': ('lengths10', 1797154520),
        'parallel/nosquare': ('nosquare', 1797154133),
        'parallel/paths': ('paths', 1797153798),
        'parallel/six': ('six', 1797142129),
        'rectangle/double_miss': ('simple0', 1797155311),
        'rectangle/hidden/partners': ('partners', 1797152753),
        'rectangle/hidden/positive': ('positive', 1797151647),
        'rectangle/nohex': ('nohex', 1797152969),
    }
    data = sys.stdin.buffer.read()
    if stem in headers:
        name, mtime = headers[stem]
        stream = gzip.GzipFile(name + '.json', 'wb', fileobj=sys.stdout.buffer, mtime=mtime)
        with io.TextIOWrapper(stream, encoding='ascii') as out:
            out.write(data.decode('ascii'))
    else:
        if '_cell' in stem or stem in ('lean/short_profiles', 'lean/next_direct'):
            data = json.dumps(json.loads(data)).encode('ascii')
        sys.stdout.buffer.write(gzip.compress(data, mtime=0))


def export(operation, root, name, key, path, option):
    root = Path(root).resolve()
    sys.path[:0] = [str(root / d) for d in ('lean', 'parallel', 'rectangle', 'rectangle/hidden')]
    if operation in ('solve', 'units'):
        with open(path) as src:
            roots = json.load(src)
    with open(path, 'w', encoding='ascii') as out:
        if operation == 'dimacs':
            sink = Dimacs(out)
            meta = formula(name, key, json.loads(option), sink)
            sink.finish()
            print(json.dumps(meta))
        else:
            if operation == 'hints':
                data = hints(name, key, option)
            elif operation == 'cells':
                source = importlib.import_module(name + 's')
                case = int(key) if name == 'short_cell' else key
                data = source.generate(case, roots_only=True)
            elif operation == 'units':
                data = units(roots)
            elif operation == 'solve':
                data = glucose(roots, option)
            else:
                raise ValueError(operation)
            json.dump(data, out, separators=(',', ':'))


if __name__ == '__main__':
    if sys.argv[1] == 'archive':
        archive(sys.argv[2])
    elif sys.argv[1] == 'permutation':
        order = list(range(int(sys.argv[2])))
        random.Random(int(sys.argv[3])).shuffle(order)
        print(json.dumps(order))
    else:
        export(*sys.argv[1:])
