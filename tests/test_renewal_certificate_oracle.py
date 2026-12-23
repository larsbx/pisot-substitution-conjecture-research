from __future__ import annotations

import copy
import io
import json
from pathlib import Path
import runpy

import pytest

ROOT = Path(__file__).parents[1]
m = runpy.run_path(str(ROOT / "oracles/python/renewal_certificate.py"))
OrderedClosure = m["OrderedClosure"]
literal_sigma, verify = m["literal_sigma"], m["verify"]
replay_long_witness = m["replay_long_witness"]
REV = "ce761cb9b32f8fd6905454a1efb5386447e1e75e"
SIGMA = literal_sigma("1/0112/001")
CAPS = (20000, 100000, 20000000)


def render(records):
    return io.StringIO("".join(json.dumps(r, separators=(",", ":"))+"\n" for r in records))


@pytest.fixture(scope="module")
def records():
    graph = OrderedClosure(SIGMA, *CAPS)
    return list(graph.records(SIGMA, REV, *CAPS))


def test_complete_nonunit_ordered_support(records):
    result = verify(render(records), REV, SIGMA)
    assert len(records[0]["roots"]) == 6
    assert result["nonproductive_count"] == 0
    assert result["cut_count"] > 0
    assert result["ordered_state_count"] > 6
    assert result["max_discovery_depth"] > 0
    rows = [r for r in records if r["record"] == "edge"]
    assert any(sum(t["parent"] == r["parent"] and t["child"] == r["child"] for t in rows) > 1
               for r in rows), "control must include literal multiplicity"
    found = [r for r in records if r["record"] == "cut" and r["source_index_delta"] != 0]
    assert found, "control must include asynchronously sourced cuts"


@pytest.mark.parametrize("kind, field, new", [
    ("header", "roots", [0]),
    ("state", "orientation", 0),
    ("state", "top", [0, 0]),
    ("state", "labels", [0]),
    ("state", "prefix_defect", [0]),
    ("state", "discovery_parent", 9),
    ("state", "discovery_depth", 99),
    ("state", "seed", 999999),
    ("state", "coincidence_depth", -9),
    ("edge", "child", -1),
    ("edge", "ordinal", 17),
    ("edge", "span", [0, 9000]),
    ("cut", "source_indices", [999, 0]),
    ("cut", "top_digits", [2, 99]),
    ("cut", "source_defect", [7, 0, 0]),
    ("cut", "scaled_defect", [0, 77, 0]),
    ("cut", "correction", [0, 0, 88]),
    ("summary", "max_first_return_length", 2),
    ("summary", "ordered_state_count", False),
    ("summary", "nonproductive_count", True),
])
def test_forged_record_refused(records, kind, field, new):
    forged = copy.deepcopy(records)
    row = next(r for r in forged if r["record"] == kind)
    assert row[field] != new or type(row[field]) is not type(new)
    row[field] = new
    with pytest.raises(ValueError, match="forged"):
        verify(render(forged), REV, SIGMA)


@pytest.mark.parametrize("kind", ["state", "edge", "cut", "summary"])
def test_omissions_refused(records, kind):
    bad = list(records)
    bad.pop(next(i for i, r in enumerate(bad) if r["record"] == kind))
    with pytest.raises(ValueError):
        verify(render(bad), REV, SIGMA)


def test_duplicate_and_extra_records_refused(records):
    bad = list(records)
    first_edge = next(i for i, r in enumerate(bad) if r["record"] == "edge")
    bad.insert(first_edge, bad[first_edge])
    with pytest.raises(ValueError):
        verify(render(bad), REV, SIGMA)
    with pytest.raises(ValueError, match="extra"):
        verify(render(records + [records[-1]]), REV, SIGMA)


def test_false_source_sigma_and_budget_refused(records):
    with pytest.raises(ValueError, match="source revision"):
        verify(render(records), "0"*40, SIGMA)
    with pytest.raises(ValueError, match="literal substitution"):
        verify(render(records), REV, literal_sigma("01/02/0"))
    for caps in ((1, 10, 100), (100, 1, 100), (100, 100, 1)):
        with pytest.raises(ValueError):
            OrderedClosure(SIGMA, *caps)
    bad = copy.deepcopy(records)
    bad[0]["normalized_state_cap"] = 1
    with pytest.raises(ValueError):
        verify(render(bad), REV, SIGMA)


def test_duplicate_json_keys_refused(records):
    bad = render(records).getvalue().replace('"record":"header"', '"record":"header","record":"header"', 1)
    with pytest.raises(ValueError, match="duplicate JSON"):
        verify(io.StringIO(bad), REV, SIGMA)


def test_finite_nonproductive_control():
    sigma = literal_sigma("0/1/2")
    graph = OrderedClosure(sigma, 100, 10, 1000)
    result = verify(render(list(graph.records(sigma, REV, 100, 10, 1000))), REV, sigma)
    assert result["ordered_state_count"] == 6
    assert result["nonproductive_count"] == 6
    assert result["max_coincidence_depth"] == -1


def test_retained_actual_long_words_and_literal_ancestry():
    fixture = json.loads((ROOT / "evidence/renewal-certificate-2026-12-12/long-witness.json").read_text())
    sigma = literal_sigma("01/22/100")
    u, v = replay_long_witness(fixture, REV, sigma)
    assert len(u) == len(v) == 48_020
    assert fixture["max_linf_defect"] == 12
    assert len(fixture["cuts"]) == 47
    # Independent standing corpus screen binds the reported index, not a
    # bare summary from the historical census.
    from psc_research.pip_screen import pip_corpus
    member = pip_corpus()[fixture["corpus_index"]]
    assert tuple(tuple(a-1 for a in member[b]) for b in (1,2,3)) == sigma
    forged = copy.deepcopy(fixture)
    forged["cuts"][-1][2] -= 1
    with pytest.raises(ValueError, match="forged literal ancestry"):
        replay_long_witness(forged, REV, sigma)
    forged = copy.deepcopy(fixture)
    forged["words"][0] = "2" + forged["words"][0][1:]
    assert forged["words"][0] != fixture["words"][0]
    with pytest.raises(ValueError, match="retained words"):
        replay_long_witness(forged, REV, sigma)

@pytest.mark.parametrize("literal,n,length,expansion,ordered", [
    ("01/02/0",6,4,44,11), ("1/0112/001",69,53,5764,136),
    ("0/1/2",3,2,12,6),
])
def test_exact_individual_cap_thresholds(literal,n,length,expansion,ordered):
    sigma = literal_sigma(literal)
    graph = OrderedClosure(sigma,n,length,expansion)
    assert graph.summary()["ordered_state_count"] == ordered
    assert graph.summary()["ordered_expansion_units"] == expansion
    assert graph.summary()["max_first_return_length"] == length
    for caps in ((n-1,length,expansion),(n,length-1,expansion),(n,length,expansion-1)):
        with pytest.raises(ValueError):
            OrderedClosure(sigma,*caps)
