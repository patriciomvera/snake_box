#!/usr/bin/env python3
"""Reproduce postordered high-bank module lists without invoking Lean.

Run python3 -B closure.py --workspace /workspace to check the pinned bank and
recompute the graph from local source headers. With just higher.tsv and the
included graph, run python3 -B closure.py --index PATH --from-graph.
Files are compared on readback. --write creates missing manifests only.
The .names files omit the common Higher-base objects and Lean's libraries.
This inventories imports and does not establish any theorem.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
HIGHER = '635b946751535aa53c17db70189ea4a03201b293088bead764b359cb21551c6b'
GUEST = 'c7dac02d1ea272b2f0c0e10a55c0c2663deb2e893d3e9ab458933814de45f29c'
BASE = '5dbb8fc92cf8a85104c74379486f0f8c95bcc9af6c7749c46c0ad4da8b1633a1'
GRAPH = '61342680b8020558b145197e9b1f6b5ced25698c0c3bc4388cb1aaab22def9d8'
TARGETS = [('six', 'FinishSix', 657, 15656224288),
           ('five', 'FinalFive', 2515, 59045207024),
           ('seven', 'FinalSeven', 1226, 26950825760)]

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def read_pin(p, expected):
    b = p.read_bytes()
    require(sha256(b).hexdigest() == expected, f'bad SHA-256 for {p}')
    return b

def manifest(path, data, write):
    if write and not path.exists():
        with path.open('xb') as f:
            f.write(data)
    require(path.read_bytes() == data, f'manifest differs at {path}')

def local_graph(root, names):
    graph = {}
    # The pinned sources use a single module per import line.
    def read(m, data):
        imports = tuple(x.decode() for x in re.findall(rb'^import\s+([\w.]+)', data, re.M))
        require(m not in graph or graph[m] == imports, f'ambiguous imports in {m}')
        graph[m] = imports
    def header(p):
        if p.stem in names:
            with p.open('rb') as f:
                read(p.stem, f.read(51200))
    src = root/'higher/resume/next'
    for directory in ['FiveNew', 'ExactSix', 'Seven', 'Six', 'TripleA', 'TripleB',
                      'F61', 'Support5', 'Bindings']:
        for p in (src/directory).rglob('*.lean'):
            header(p)
    base = root/'snake_box/src/base/Higher-base'
    for directory in [src, root/'higher/H5', base, base/'src']:
        for p in directory.glob('*.lean'):
            header(p)
    for directory in (src/'ExactSix', src/'ExactSix/Forty'):
        for p in directory.glob('*.zip'):
            if '-' in p.stem or p.stem not in names:
                continue
            with ZipFile(p) as f:
                name = p.stem+'.lean'
                if name in f.namelist():
                    read(p.stem, f.read(name)[:51200])
    with ZipFile(src/'ExactSix/ExactBridges.zip') as f:
        for n in f.namelist():
            if n.endswith('.lean') and Path(n).stem in names:
                read(Path(n).stem, f.read(n)[:51200])
    require(names == graph.keys(), 'missing source header(s)')
    return graph

def postorder(terminal, graph):
    ordered = []
    seen = set()
    stack = set()
    def visit(m):
        if m not in graph:
            require(m.split('.')[0] in {'Init', 'Lean', 'Std'}, f'unknown import {m}')
            return
        if m in seen:
            return
        require(m not in stack, f'import cycle at {m}')
        stack.add(m)
        for dep in graph[m]:
            visit(dep)
        stack.remove(m)
        seen.add(m)
        ordered.append(m)
    visit(terminal)
    return ordered

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--workspace', type=Path, default=Path('/workspace'))
    p.add_argument('--index', type=Path)
    p.add_argument('--from-graph', action='store_true')
    p.add_argument('--write', action='store_true')
    args = p.parse_args()
    integration = args.workspace/'integration-4e7'
    index = args.index or integration/'partial/manifests/higher.tsv'
    high = {m:(int(n), h) for m, n, h, src, member in
            map(str.split, read_pin(index, HIGHER).decode().splitlines())}
    require(len(high) == 4371, 'higher index count')
    gp = HERE/'imports.tsv'
    if args.from_graph:
        rows = [l.split('\t') for l in gp.read_text().splitlines()]
        graph = {r[0]:tuple(r[2:]) for r in rows}
        sizes = {r[0]:int(r[1]) for r in rows}
        base = {m:n for m,n in sizes.items() if m not in high}
        require(all(sizes[m] == n for m,(n,h) in high.items()), 'index size mismatch')
    else:
        guest = read_pin(integration/'guest567-full.tsv', GUEST)
        compare = {m:(int(n), h) for m, src, n, h in map(str.split, guest.decode().splitlines())}
        require(high == compare, 'guest index differs from higher.tsv')
        f = args.workspace/'higher/Higher-base.zip'
        read_pin(f, BASE)
        with ZipFile(f) as z:
            base = {Path(i.filename).stem:i.file_size for i in z.infolist()
                    if i.filename.startswith('objects/') and i.filename.endswith('.olean')}
        require(not base.keys() & high.keys(), 'base and high overlap')
        sizes = dict(base, **{m:n for m,(n,h) in high.items()})
        graph = local_graph(args.workspace, sizes.keys())
    require(len(base) == 1948 and sum(base.values()) == 182704808, 'base index mismatch')
    data = ''.join('\t'.join([m, str(sizes[m]), *graph[m]])+'\n' for m in sorted(graph))
    require(sha256(data.encode()).hexdigest() == GRAPH, 'source graph differs from 39e187382')
    manifest(gp, data.encode(), args.write)
    sets = []
    for tag, root, count, total in TARGETS:
        all_names = postorder(root, graph)
        require(base.keys() <= set(all_names), f'base incomplete for {root}')
        names = [m for m in all_names if m in high]
        require(len(names) == count and sum(sizes[m] for m in names) == total, root)
        data = ''.join(m+'\n' for m in names).encode()
        manifest(HERE/(tag+'.names'), data, args.write)
        print(tag, root, count, total, sha256(data).hexdigest())
        sets.append(set(names))
    print('common outside base', len(set.intersection(*sets)))
    print('unused higher entries', sorted(high.keys() - set.union(*sets)))

if __name__ == '__main__':
    main()
