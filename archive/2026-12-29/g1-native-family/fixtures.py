"""Build small replay controls using the repository's pinned independent oracle."""
import copy
import io
import json
from pathlib import Path
import runpy
import sys


def make(root, folder, source):
    oracle = runpy.run_path(str(root / 'oracles/python/renewal_certificate.py'))
    folder.mkdir(parents=True, exist_ok=True)
    for label, literal in [('trib', '01/02/0'), ('identity', '0/1/2'), ('dup', '00/00/00'), ('two', '1/0112/001')]:
        sigma = oracle['literal_sigma'](literal)
        caps = (3000, 1000, 100000)
        graph = oracle['OrderedClosure'](sigma, *caps)

        def emit(name, g, positive=False):
            data = ''.join(json.dumps(r, separators=(',', ':')) + '\n'
                           for r in g.records(sigma, source, *caps))
            try:
                summary = oracle['verify'](io.StringIO(data), source, sigma)
            except ValueError:
                if positive:
                    raise
                print('ORACLE REFUSE', name)
            else:
                if not positive:
                    raise ValueError('bad control accepted')
                print('ORACLE ACCEPT', name, summary['ordered_state_count'], summary['edge_count'])
            (folder / (name + '.jsonl')).write_text(data)

        emit(label, graph, True)
        if label not in ('dup','two'):
            continue
        if label == 'dup':
            # Replace an edge by another slot in the same row, preserving its target.
            alternatives = [(i,p,j) for i,p in enumerate(graph.parent) if p >= 0
                            for j,v in enumerate(graph.rows[p]) if i == v and j != graph.ordinal[i]]
            i,p,j = alternatives[0]
            g = copy.deepcopy(graph)
            g.ordinal[i] = j
            print('ORDINAL', i, p, graph.ordinal[i], '->', j)
            emit('ordinal', g)
            continue
        # A different shortest-path parent of a leaf, also changing the seed
        # if necessary. No local parent equation is broken.
        i,p,j = next((v,p,j) for p,row in enumerate(graph.rows) for j,v in enumerate(row)
                     if graph.depth[p]+1 == graph.depth[v] and p != graph.parent[v]
                     and v not in graph.parent)
        g = copy.deepcopy(graph)
        g.parent[i], g.ordinal[i], g.seed[i] = p, j, g.seed[p]
        print('PARENT', i, graph.parent[i], '->', p)
        emit('parent', g)
        # Relabel two complete nonseed orientation pairs, preserving all
        # references, order within a pair, and the first-longest convention.
        g = copy.deepcopy(graph)
        a,b = [i for i in range(6,len(g.states)) if g.sign[i] == 1
               and g.states[i][0] != g.states[i][1]][:2]
        perm = list(range(len(g.states)))
        for d in (0,1):
            perm[a+d],perm[b+d] = b+d,a+d
        for name in ('states','cuts','depth','hit','ordinal'):
            setattr(g,name,[getattr(graph,name)[i] for i in perm])
        g.rows = [[perm[w] for w in graph.rows[i]] for i in perm]
        g.seed = [perm[graph.seed[i]] for i in perm]
        g.parent = [perm[graph.parent[i]] if graph.parent[i] >= 0 else -1 for i in perm]
        print('ORDER', a, b)
        emit('order', g)


if __name__ == '__main__':
    make(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3])


def packet_controls(path, target):
    """Use small canonical packet records from #728 for the mutation controls."""
    import shutil
    target.mkdir(parents=True, exist_ok=True)
    for name in ['trib.json', 'nonunit.json']:
        if (path / name).resolve() != (target / name).resolve():
            shutil.copyfile(path / name, target / name)
    record = json.loads((path / 'nonunit.json').read_text())
    for name, mutate in {
        'edge': lambda r: r['rows'][0].pop(),
        'position': lambda r: r['rows'][0][0].__setitem__(2, 3),
        'seed': lambda r: r['seed_ids'].pop(),
        'rank': lambda r: r['ranks'].__setitem__(0, 0),
        'root': lambda r: r['chi'].__setitem__(0, 999),
        'field': lambda r: r['lengths'][0].__setitem__(0, -999),
        'budget': lambda r: r.update(L=r['L']-1),
        'power': lambda r: r.update(K=1),
        'unknown': lambda r: r.update(extra=0),
        'duplicate': lambda r: None,
    }.items():
        r = copy.deepcopy(record)
        mutate(r)
        data = json.dumps(r, separators=(',', ':')) + '\n'
        if name == 'duplicate':
            data = '{"D":6,' + data[1:]
        (target / ('bad-' + name + '.json')).write_text(data)
