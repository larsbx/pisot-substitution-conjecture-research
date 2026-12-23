"""Generate positive transcripts from #718's exact independent oracle, then falsify
specific projection fields. No producer execution is claimed by this fixture."""
import copy
import hashlib
import json
import pathlib
import runpy
import sys

PIN = "dfc13b113f60560320f0aa0245b216c072be72e2"
ORACLE_SHA256 = "c58e46172a59efa9abffe7b3384b403f4c8669b70d9c639e56c89254bcbc611e"


def main():
    oracle = pathlib.Path(sys.argv[1])
    out = pathlib.Path(sys.argv[2])
    assert hashlib.sha256(oracle.read_bytes()).hexdigest() == ORACLE_SHA256
    m = runpy.run_path(str(oracle))
    out.mkdir(parents=True, exist_ok=True)
    caps = (20000, 100000, 20000000)

    def write(name, rows):
        text = "".join(json.dumps(x, separators=(",", ":")) + "\n" for x in rows)
        (out / (name + ".jsonl")).write_text(text)

    positive = {}
    for name, literal, count in [("nonunit", "1/0112/001", 136), ("identity", "0/1/2", 6), ("trib", "01/02/0", 11)]:
        s = m["literal_sigma"](literal)
        rows = list(m["OrderedClosure"](s, *caps).records(s, PIN, *caps))
        write(name, rows)
        with (out / (name + ".jsonl")).open() as f:
            assert m["verify"](f, PIN, s)["ordered_state_count"] == count
        positive[name] = rows
    r = positive["nonunit"]
    firstedge = next(i for i,x in enumerate(r) if x['record']=='edge')
    firstchild = next(i for i,x in enumerate(r) if x['record']=='state' and x['discovery_depth']>0)
    for name, fn in [
        ('missing_edge', lambda a:a.pop(firstedge)),
        ('wrong_child', lambda a:a[firstedge].update(child=(a[firstedge]['child']+1)%136)),
        ('wrong_rank', lambda a:a[firstchild].update(discovery_depth=a[firstchild]['discovery_depth']+1)),
        ('wrong_hit', lambda a:next(x for x in a if x['record']=='state' and x['coincidence_depth']>0).update(coincidence_depth=0)),
        ('wrong_ordinal', lambda a:a[firstedge].update(ordinal=99)),
        ('wrong_source', lambda a:a[0].update(source_revision='0'*40)),
        ('wrong_seed', lambda a:a[0].update(roots=[0])),
        ('missing_summary', lambda a:a.pop()),
        ('duplicate_state', lambda a:a.insert(1,copy.deepcopy(a[1]))),
        ('bad_letter', lambda a:a[1]['top'].__setitem__(0,3)),
        ('extra_record', lambda a:a.append(copy.deepcopy(a[-1]))),
    ]:
        a=copy.deepcopy(r); fn(a); write(name,a)
    a=copy.deepcopy(positive['identity']); a[1]['coincidence_depth']=0; a[-1]['max_coincidence_depth']=0; a[-1]['nonproductive_count']=5
    write('nonproductive_identity_lie', a)
    # Forge multiplicity but preserve projection header count and row ordinals.
    for name, add in [('omitted_occurrence_reindexed', False), ('duplicated_occurrence_reindexed', True)]:
        a=copy.deepcopy(r); parent=a[firstedge]['parent']
        if add: a.insert(firstedge, copy.deepcopy(a[firstedge]))
        else: a.pop(firstedge)
        for k, row in enumerate(x for x in a if x['record']=='edge' and x['parent']==parent): row['ordinal']=k
        a[-1]['edge_count'] += 1 if add else -1
        write(name,a)

if __name__ == '__main__':
    main()
