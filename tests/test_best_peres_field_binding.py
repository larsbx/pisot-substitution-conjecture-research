from pathlib import Path
from fractions import Fraction as Q
import runpy
import pytest
m=runpy.run_path(str(Path(__file__).parents[1]/"oracles/python/best_peres_field_binding.py"))
lift, cmp, mul, lower = (m[k] for k in ("native_delta","comparison","mul_beta","lower"))

def test_integral_lift_and_off_lattice():
    lengths=((2,0,0),(0,1,0),(0,0,1))
    assert lift(lengths,(2,-1,0))==(-1,1,0)
    with pytest.raises(ValueError,match="off lattice"):
        lift(lengths,(1,0,0))
    with pytest.raises(ValueError,match="singular"):
        lift((lengths[0],lengths[0],lengths[2]),(0,0,0))

def test_tribonacci_exact_sign():
    c=(-1,-1,-1)
    for a,want in [((-1,1,0),1),((2,-1,0),1),((-2,1,0),-1),((0,0,0),0)]:
        sign,interval=cmp(c,a)
        assert sign==want
        if interval is not None:
            assert lower(tuple(sign*x for x in a),*interval)>0
    assert mul(c,(0,0,1))==(1,1,1)

def test_refusal_on_unbound_root():
    with pytest.raises(ValueError,match="reducible"):
        cmp((0,-1,0),(1,0,0))
    with pytest.raises(ValueError,match="invalid interval"):
        lower((1,0,0),Q(2),Q(1))


def test_serialized_literal_tribonacci_witness():
    import json
    from copy import deepcopy
    base={
        "chi":[-1,-1,-1],"sigma":[[0,1],[0,2],[0]],
        "lengths":[[0,1,0],[0,-1,1],[1,0,0]],
        "states":[[0,1,[0,0,0]],[1,2,[0,0,0]]],
        "lifts":[[0,0,0],[0,0,0]],
        "rows":[[[1,1,1]],[]],"exits":[[[0,0]],[[0,0]]],
        "rank":[0,0],"choice":[None,None],"D":1,"q":[3,4],
        "differences":[[-1,3,0],[0,3,0]],
    }
    replay=m["replay_payload"]
    assert replay(json.loads(json.dumps(base)))==[(-1,3,0),(0,3,0)]
    bad=deepcopy(base); bad["rows"][0].append([1,1,1])
    with pytest.raises(ValueError,match="forged"): replay(bad)
    bad=deepcopy(base); bad["lifts"][0]=[1,0,0]
    with pytest.raises(ValueError,match="forged"): replay(bad)
    bad=deepcopy(base); bad["q"]=[1,10]
    with pytest.raises(ValueError,match="false block"): replay(bad)
    bad=deepcopy(base); bad["states"].pop()
    with pytest.raises(ValueError,match="incomplete"): replay(bad)
