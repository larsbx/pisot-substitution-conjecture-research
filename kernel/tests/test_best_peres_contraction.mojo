from std.testing import assert_true
from mojo_smoke.claims import require_contract
from psc.overlap_seed_patch import OverlapState, build_seed_overlap_tables, build_seed_overlap_graph_from_tables
from psc.perron_field3 import CubicElt, TileLengths3
from psc.best_peres_integral_lift import native_delta, lift_certificate
from psc.best_peres_contraction import produce, verify, literal_rows, mass

def main() raises:
    var sigma = List[List[Int]]()
    var a: List[Int] = [0, 1]
    var b: List[Int] = [0, 2]
    var c: List[Int] = [0]
    sigma.append(a^)
    sigma.append(b^)
    sigma.append(c^)
    var t = build_seed_overlap_tables(sigma)
    var g = build_seed_overlap_graph_from_tables(t)
    assert_true(not g.capped)
    var strict = List[OverlapState]()
    for p in g.states:
        if not p.is_coincidence():
            strict.append(p)
    assert_true(len(strict) > 0)
    var cert = produce(t, strict)
    verify(t, strict, cert, 20000000)
    var lifts = lift_certificate(t, strict, cert)
    assert_true(len(lifts) == len(strict))
    var index_two = TileLengths3(CubicElt(2,0,0), CubicElt(0,1,0), CubicElt(0,0,1))
    assert_true(native_delta(index_two, CubicElt(2,-1,0)) == List[Int]([-1,1,0]))
    var off_lattice = False
    try:
        _ = native_delta(index_two, CubicElt(1,0,0))
    except:
        off_lattice = True
    assert_true(off_lattice)
    # Empty support is vacuous; no maximum over an empty carrier.
    var empty = List[OverlapState]()
    var vacuous = produce(t, empty)
    assert_true(vacuous.depth == 1)
    # Adjacent intervals have no positive mass.
    assert_true(mass(t, OverlapState(0, 0, t.lengths.at(0))).is_zero())
    # Corrupt a row by adding a fabricated occurrence.
    cert.rows.adj[0].append(0)
    var rejected = False
    try:
        verify(t, strict, cert, 20000000)
    except:
        rejected = True
    assert_true(rejected)
    # The cap cannot be interpreted as loss.
    rejected = False
    try:
        _ = literal_rows(t, strict, 0)
    except:
        rejected = True
    assert_true(rejected)
    require_contract("Best–Peres exact finite literal contraction: positive complete indexed rows, independent ranks, rational block, empty and zero mass, refusal on forged multiplicity or cap")
