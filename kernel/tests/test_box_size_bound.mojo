"""Exact regressions for the size bound N(sigma) of the box graph
(Lemmas 1 and 2 of docs/ppvc-effective-depth-bound-2026-12-16.md)."""

from std.testing import assert_equal, assert_false, assert_raises, assert_true
from finite_exact.rat_q import Q
from mojo_smoke.claims import require_contract
from psc.box_size_bound import BOUND_STEPS, BoxSizeBound, CheckedVerdict, require_within, sqrt_lower, start_box
from psc.corpus import pip_corpus
from psc.exact import q_int, q_string
from psc.overlap_seed_patch import build_seed_overlap_tables
from psc.perron_field3 import CubicElt
from psc.vertex_coincidence import ConjugateRoots, box_radii, box_start_states, length_matrix, offset_vector


def named() -> List[List[List[Int]]]:
    """Tribonacci, plastic, golden pump, cube: the specimens of the note's table."""
    return [[[0, 1], [0, 2], [0]], [[1], [2], [0, 1]], [[1], [0, 2, 1], [0, 0, 1]], [[1], [2, 2, 2], [0, 2, 2, 2]]]


def within(w: List[Int], radii: List[Int]) -> Bool:
    for m in range(3):
        if abs(w[m]) > radii[m]:
            return False
    return True


def test_start_box_holds_every_start_and_the_radii_do_not() raises:
    """Lemma 1 needs a box around the starts actually used. The radii of
    Proposition V are not one: the start set is a superset of theirs."""
    var specimens = named()
    var outside = 0
    for s in range(len(specimens)):
        var tables = build_seed_overlap_tables(specimens[s])
        var radii = box_radii(tables)
        var box = start_box(tables, radii)
        var lengths = length_matrix(tables)
        var cache = Dict[CubicElt, Int]()
        for state in box_start_states(tables, radii, cache):
            var w = offset_vector(lengths, state.shift)
            assert_true(within(w, box))
            outside += 0 if within(w, radii) else 1
    assert_true(outside > 0)


def test_named_specimens_obey_the_bound() raises:
    var specimens = named()
    var states: List[Int] = [743, 9913, 61337, 85287]
    var deepest: List[Int] = [3, 14, 15, 17]
    var boxes: List[String] = ["28215", "2500875", "21692853", "50394555"]
    var volumes: List[String] = ["17866", "217343", "1027694", "1527120"]
    var tight_volumes: List[String] = ["14036", "71178", "412784", "1159843"]
    for s in range(len(specimens)):
        var c = CheckedVerdict(specimens[s])
        assert_equal(c.verdict.states, states[s])
        assert_equal(c.verdict.deepest, deepest[s])
        assert_equal(q_string(c.bound.box), boxes[s])
        assert_equal(q_string(c.bound.volume), volumes[s])
        # the box of Proposition V itself; K_V does not depend on the start superset
        var tight = BoxSizeBound(build_seed_overlap_tables(specimens[s]), c.verdict.radii)
        assert_equal(q_string(tight.volume), tight_volumes[s])
        assert_true(q_int(deepest[s]).lt(tight.value()))


def test_real_conjugates_agree_with_the_floating_oracle() raises:
    """The named specimens all have a complex pair. These two have two real
    contracting conjugates; the counts are those of the archived floating
    probe's `run` on the same substitutions, with the same radii."""
    var specimens: List[List[List[Int]]] = [[[1], [0, 2], [0, 2, 2]], [[0, 1], [1, 1, 2], [0, 1, 1]]]
    var boxes: List[String] = ["64125", "118125"]
    var volumes: List[String] = ["16373", "25052"]
    for s in range(len(specimens)):
        var tables = build_seed_overlap_tables(specimens[s])
        assert_false(ConjugateRoots(tables).is_complex)
        var bound = BoxSizeBound(tables, box_radii(tables))
        assert_equal(q_string(bound.box), boxes[s])
        assert_equal(q_string(bound.volume), volumes[s])
        assert_true(CheckedVerdict(specimens[s]).verdict.holds)


def test_a_violation_is_refused() raises:
    """Controls 2 and 3 of the note, on a graph with its numbers altered."""
    var c = CheckedVerdict(named()[0])
    require_within(c.verdict, q_int(c.verdict.states))
    with assert_raises(contains="exceeds N(sigma)"):
        require_within(c.verdict, q_int(c.verdict.states - 1))
    var deep = c.verdict.copy()
    deep.deepest = deep.states
    with assert_raises(contains="K_V exceeds"):
        require_within(deep, q_int(deep.states))
    # Lemma 3 assumes that every vertex reaches offset zero
    deep.holds = False
    require_within(deep, q_int(deep.states))
    # a capped graph is not a closure
    deep.capped = True
    require_within(deep, q_int(0))


def test_the_square_root_is_a_lower_bound() raises:
    var slack = Q(Int64((1 << BOUND_STEPS) + 1), Int64(1 << BOUND_STEPS))
    for n in range(1, 60):
        var s = sqrt_lower(q_int(n))
        assert_true(s.square().le(q_int(n)))
        assert_true(q_int(n).lt(s.mul(slack).square()))
    with assert_raises(contains="|det| >= 1"):
        _ = sqrt_lower(q_int(0))


def test_a_corpus_slice_obeys_the_bound() raises:
    """`CheckedVerdict` raises on a violation. The full corpus is `box_size_bound_census.mojo`."""
    var corpus = pip_corpus()
    for s in range(0, len(corpus), len(corpus) // 12):
        var c = CheckedVerdict(corpus[s].sigma)
        assert_false(c.verdict.capped)
        assert_true(c.verdict.holds)


def main() raises:
    test_start_box_holds_every_start_and_the_radii_do_not()
    test_named_specimens_obey_the_bound()
    test_real_conjugates_agree_with_the_floating_oracle()
    test_a_violation_is_refused()
    test_the_square_root_is_a_lower_bound()
    test_a_corpus_slice_obeys_the_bound()
    require_contract("box-graph size bound (Lemmas 1 and 2): every start vertex lies in start_box and not always in the Proposition V radii; states <= N(sigma) and K_V <= N(sigma) - 1 on tribonacci, plastic, golden pump, cube, two specimens with real conjugates and 13 corpus specimens; altered counts are refused; a capped graph is not compared")
