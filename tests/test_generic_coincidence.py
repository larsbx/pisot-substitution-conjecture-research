"""Independent fixture and adversarial replay controls (canonical Mojo in CI)."""
import importlib.util
import json
from pathlib import Path
import pytest

spec=importlib.util.spec_from_file_location('generic_oracle',Path(__file__).resolve().parents[1]/'oracles/python/generic_coincidence.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)

@pytest.fixture(scope='module')
def log():
    lines=[]
    for name in ['2','3','4','5','10','nonunit']:
        o,seeds=m.fixture(name);s,rows=o.certificate(seeds)
        field=[[str(x) for x in o.mod],str(o.lo),str(o.hi),o.words,[[str(x) for x in p] for p in o.lengths],[[a,b,list(d)] for a,b,d in seeds]]
        lines.append(f'FIELD|{name}|{json.dumps(field)}')
        lines.append(f'CASE|{name}|{json.dumps(s)}')
        lines.extend(f'ROW|{name}|{json.dumps(row)}' for row in rows)
    return '\n'.join(lines)

def test_replay(log):
    m.replay(log)

@pytest.mark.parametrize('idx,value',[(3,[0,0]),(4,['0']),(5,[]),(6,[-1,-1]),(7,99),(8,99)])
def test_forged_row(log,idx,value):
    lines=log.splitlines();prefix,name,body=lines[2].split('|',2);row=json.loads(body);row[idx]=value
    if row==json.loads(body):row[idx]=None
    lines[2]=f'{prefix}|{name}|{json.dumps(row)}'
    with pytest.raises(m.Refusal):m.replay('\n'.join(lines))

def test_missing_and_duplicate(log):
    lines=log.splitlines()
    for bad in [lines[:2]+lines[3:],lines[:3]+[lines[2]]+lines[3:],lines+[lines[0]],lines[1:]]:
        with pytest.raises(m.Refusal):m.replay('\n'.join(bad))

def test_caps_and_nonproductive():
    o,seeds=m.fixture('3')
    with pytest.raises(m.Refusal):o.explore(seeds,0)
    with pytest.raises(m.Refusal):o.explore(seeds,1000,1)
    with pytest.raises(m.Refusal):o.explore([(0,0,(1,0,0))])
    o=m.Oracle([-2,1],1,3,[[0,0],[1,1]],[[1],[1]])
    with pytest.raises(m.Refusal):o.certificate([(0,1,(0,0))])
    with pytest.raises(m.Refusal):m.Oracle([-2,1],1,3,[[0,0],[1,1]],[[1],[0]])

def test_exact_dimensions():
    expected={'2':[6,6,3,3,4],'3':[18,28,4,7,8],'4':[36,76,5,15,16],'5':[60,160,6,31,32],'10':[270,1470,11,1023,1024],'nonunit':[18,144,6,31,32]}
    for name,summary in expected.items():
        o,seeds=m.fixture(name)
        assert o.certificate(seeds)[0]==summary

@pytest.mark.parametrize('idx,value',[
    (0,['1','1']), (1,'3'), (2,'1'), (3,[[0],[0]]),
    (4,[['7'],['1']]), (5,[])])
def test_forged_field(log,idx,value):
    lines=log.splitlines()
    prefix,name,body=lines[0].split('|',2)
    field=json.loads(body);field[idx]=value
    lines[0]=f'{prefix}|{name}|{json.dumps(field)}'
    with pytest.raises(m.Refusal):m.replay('\n'.join(lines))
