"""Generate #718 exact-oracle JSONL controls for the cut/metadata projection."""
import copy
import hashlib
import json
import pathlib
import runpy
import sys

PIN = 'dfc13b113f60560320f0aa0245b216c072be72e2'
ORACLE_SHA256 = 'c58e46172a59efa9abffe7b3384b403f4c8669b70d9c639e56c89254bcbc611e'


def main():
    oracle = pathlib.Path(sys.argv[1]); out = pathlib.Path(sys.argv[2])
    assert hashlib.sha256(oracle.read_bytes()).hexdigest() == ORACLE_SHA256
    m = runpy.run_path(str(oracle)); out.mkdir(parents=True, exist_ok=True)
    caps = (20000, 100000, 20000000)

    def save(name, rows):
        (out / (name + '.jsonl')).write_text(''.join(json.dumps(r, separators=(',', ':')) + '\n' for r in rows))

    positive = {}
    for name, literal, states, cuts in [('nonunit','1/0112/001',136,844),('trib','01/02/0',11,14),('identity','0/1/2',6,0)]:
        sig=m['literal_sigma'](literal)
        rows=list(m['OrderedClosure'](sig,*caps).records(sig,PIN,*caps)); save(name,rows)
        with (out/(name+'.jsonl')).open() as f:
            s=m['verify'](f,PIN,sig); assert (s['ordered_state_count'],s['cut_count'])==(states,cuts)
        positive[name]=rows
    rows=positive['nonunit']; state=next(i for i,r in enumerate(rows) if r['record']=='state')
    edge=next(i for i,r in enumerate(rows) if r['record']=='edge')
    cut=next(i for i,r in enumerate(rows) if r['record']=='cut')
    async_cut=next(i for i,r in enumerate(rows) if r['record']=='cut' and r['source_index_delta']!=0)
    # Change individual fields without changing framing or shape.
    for name,i,field,value in [
        ('label',state,'labels',[88]+rows[state]['labels'][1:]),
        ('prefix',state,'prefix_defect',[1]+rows[state]['prefix_defect'][1:]),
        ('span',edge,'span',[0,999]),
        ('source_index',async_cut,'source_indices',[999,rows[async_cut]['source_indices'][1]]),
        ('index_delta',async_cut,'source_index_delta',-rows[async_cut]['source_index_delta']),
        ('source_defect',async_cut,'source_defect',[rows[async_cut]['source_defect'][0]+1,*rows[async_cut]['source_defect'][1:]]),
        ('scaled',async_cut,'scaled_defect',[rows[async_cut]['scaled_defect'][0]+1,*rows[async_cut]['scaled_defect'][1:]]),
        ('correction',async_cut,'correction',[rows[async_cut]['correction'][0]+1,*rows[async_cut]['correction'][1:]]),
        ('offset',cut,'top_digits',[rows[cut]['top_digits'][0],999]),
        ('label_digit',cut,'bottom_digits',[(rows[cut]['bottom_digits'][0]+1)%3,rows[cut]['bottom_digits'][1]]),
        ('boundary',cut,'position',0),
        ('wrong_owner',cut,'parent',len(positive['nonunit'])),
        ('source_revision',0,'source_revision','0'*40),
    ]:
        assert value != rows[i][field]
        bad=copy.deepcopy(rows);bad[i][field]=value;save(name,bad)
    # Joined gate must reject graph-only alterations even when cut metadata is unchanged.
    bad=copy.deepcopy(rows); bad[edge]['child']=(bad[edge]['child']+1)%136; save('graph_child',bad)
    i=next(i for i,r in enumerate(rows) if r['record']=='state' and r['discovery_depth']>0)
    bad=copy.deepcopy(rows); bad[i]['discovery_depth']+=1; save('graph_rank',bad)
    # Counts are adjusted so only semantic cut completeness can refuse.
    for name,extra in [('missing_cut',False),('duplicate_cut',True)]:
        bad=copy.deepcopy(rows)
        if extra: bad.insert(cut,copy.deepcopy(bad[cut]))
        else: bad.pop(cut)
        bad[-1]['cut_count'] += 1 if extra else -1
        save(name,bad)
    a,b=next((i,i+1) for i in range(cut,len(rows)-1) if rows[i]['record']==rows[i+1]['record']=='cut' and rows[i]['parent']==rows[i+1]['parent'])
    bad=copy.deepcopy(rows);bad[a],bad[b]=bad[b],bad[a];save('reordered_cuts',bad)

if __name__ == '__main__':main()
