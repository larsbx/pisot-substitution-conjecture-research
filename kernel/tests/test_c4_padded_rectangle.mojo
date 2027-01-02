"""Padded-rectangle census kernel: literal factorization, padding and the sensitivity control."""

from std.testing import assert_equal, assert_true, assert_false
from mojo_smoke.claims import require_contract
from psc.c4_padded_rectangle import (
    words, loop, conjugated_loop, factors, branched, power, irreducible_nonunit, search_padded,
)


def test_factorization_is_trivial_loop() raises:
    # u_ij = p_i q_j with p = (0, 12), q = (2, 01).
    var u: List[List[Int]] = [[0, 2], [0, 0, 1], [1, 2, 2], [1, 2, 0, 1]]
    assert_true(factors(u))
    assert_equal(len(loop(u)), 0)
    var x: List[List[Int]] = [[0], [1], [1], [0]]
    assert_true(branched(x))
    assert_false(factors(x))
    assert_equal(loop(x), [1, -2, 1, -2])


def test_padding_conjugates_the_loop() raises:
    var u: List[List[Int]] = [[0], [1], [1], [0]]
    var v: List[List[Int]] = [[2, 0, 1], [2, 1], [0, 1, 1], [0, 0]]  # l = (2, 0), r = (1, -)
    assert_equal(loop(v), conjugated_loop([2], u))


def test_hypotheses() raises:
    var s: List[List[Int]] = [[1], [2], [0, 0]]  # x^3 - 2
    assert_true(irreducible_nonunit(s))
    var t: List[List[Int]] = [[0], [1], [2, 2]]  # reducible
    assert_false(irreducible_nonunit(t))
    var fib: List[List[Int]] = [[0, 1], [0, 2], [0]]  # Tribonacci: unit
    assert_false(irreducible_nonunit(fib))
    assert_equal(power(s, 2), [[2], [0, 0], [1, 1]])


def test_search_sensitivity() raises:
    var search = words(3)
    assert_equal(len(search), 40)
    # Under the hypotheses every padded rectangle factors (search raises otherwise).
    var s: List[List[Int]] = [[1], [2], [0, 0]]
    for n in [1, 2]:
        _ = search_padded(power(s, n), search, False)
    # Off them, the same search finds a branched padded rectangle of nonempty words.
    var t: List[List[Int]] = [[0], [1], [2, 2]]
    assert_equal(search_padded(t, search, True).branched_nonempty, 1)
    var identity: List[List[Int]] = [[0], [1], [2]]
    assert_equal(search_padded(identity, search, True).branched_nonempty, 1)
    var raised = False
    try:
        _ = search_padded(t, search, False)
    except:
        raised = True
    assert_true(raised)


def main() raises:
    test_factorization_is_trivial_loop()
    test_padding_conjugates_the_loop()
    test_hypotheses()
    test_search_sensitivity()
    require_contract("literal padded rectangles: loop triviality equals literal factorization, padding conjugates the loop, the bounded search is sensitive off the irreducible nonunit hypotheses; an exact bounded census, not a proof of no_branched_padded_rectangle")
    print("c4 padded rectangle: OK")
