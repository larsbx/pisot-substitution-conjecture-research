"""The seven-state carry automaton for metallic bases (`psc.metallic_carry`).

Pinned here:

* the transition and the explicit seven-state set agree with the Lean module
  `PscVerif.BetaMetallicCarry` (`value_eq_iff_seven`, `seven_reachable`):
  exactly the seven states are reachable for every `m` in `1..12`;
* the collisions named in the beta-numeration notes are accepted, and their
  near misses are rejected;
* on the complete finite domain of lassos with prefix length at most two and
  period length one or two, over `{0, ..., m}` for `m = 1, 2, 3`, the number of
  ordered pairs with equal value is pinned. The independent oracle
  `oracles/python/metallic_carry.py` reproduces the same counts by exact
  arithmetic in `Q(sqrt(m^2 + 4))`;
* malformed input raises.
"""

from std.testing import assert_equal, assert_false, assert_true

from mojo_smoke.claims import require_contract
from psc.metallic_carry import Carry, carry_step, in_seven, lasso_equal, reachable_states, seven_states


def w(*digits: Int) -> List[Int]:
    var out = List[Int]()
    for d in digits:
        out.append(d)
    return out^


def all_words(m: Int, length: Int) -> List[List[Int]]:
    var out = List[List[Int]]()
    out.append(List[Int]())
    for _ in range(length):
        var nxt = List[List[Int]]()
        for i in range(len(out)):
            for d in range(m + 1):
                var x = out[i].copy()
                x.append(d)
                nxt.append(x^)
        out = nxt^
    return out^


def equal_pair_count(m: Int) raises -> Int:
    var prefixes = List[List[Int]]()
    for n in range(3):
        var ws = all_words(m, n)
        for i in range(len(ws)):
            prefixes.append(ws[i].copy())
    var periods = List[List[Int]]()
    for n in range(1, 3):
        var ws = all_words(m, n)
        for i in range(len(ws)):
            periods.append(ws[i].copy())
    var count = 0
    for i in range(len(prefixes)):
        for j in range(len(periods)):
            for k in range(len(prefixes)):
                for l in range(len(periods)):
                    if lasso_equal(m, prefixes[i], periods[j], prefixes[k], periods[l]):
                        count += 1
    return count


def test_states() raises:
    for m in range(1, 13):
        var r = reachable_states(m)
        var s = seven_states(m)
        assert_equal(len(r), 7)
        for i in range(len(s)):
            assert_true(in_seven(m, s[i]))
            var hit = False
            for j in range(len(r)):
                if r[j] == s[i]:
                    hit = True
            assert_true(hit)
    # Transition calibration.
    assert_true(carry_step(1, Carry(0, 0), 1) == Carry(1, 0))
    assert_true(carry_step(1, Carry(1, 0), -1) == Carry(-1, 1))
    assert_true(carry_step(2, Carry(1, 1), 0) == Carry(1, 3))
    assert_false(in_seven(1, Carry(2, 0)))
    assert_false(in_seven(3, Carry(0, 2)))


def test_collisions() raises:
    var zero = w(0)
    # Golden base: 100 0^omega = 011 0^omega, 1 0^omega = (01)^omega.
    assert_true(lasso_equal(1, w(1, 0, 0), zero, w(0, 1, 1), zero))
    assert_true(lasso_equal(1, w(1), zero, List[Int](), w(0, 1)))
    # Near misses.
    assert_false(lasso_equal(1, w(1), zero, List[Int](), zero))
    assert_false(lasso_equal(1, w(1, 0, 1), zero, w(0, 1, 1), zero))
    for m in range(2, 7):
        # a 0 c = (a-1) m (c+1), and 1 0^omega = (0 m)^omega.
        assert_true(lasso_equal(m, w(1, 0, 0), zero, w(0, m, 1), zero))
        assert_true(lasso_equal(m, w(1), zero, List[Int](), w(0, m)))
        # Interior streams are unique.
        if m >= 3:
            assert_false(lasso_equal(m, List[Int](), w(1), List[Int](), w(2)))
        assert_false(lasso_equal(m, w(1), zero, List[Int](), zero))


def test_domain_counts() raises:
    assert_equal(equal_pair_count(1), 270)
    assert_equal(equal_pair_count(2), 690)
    assert_equal(equal_pair_count(3), 1420)


def test_malformed() raises:
    var raised = False
    try:
        _ = lasso_equal(2, w(3), w(0), w(0), w(0))
    except:
        raised = True
    assert_true(raised)
    raised = False
    try:
        _ = lasso_equal(2, w(1), List[Int](), w(0), w(0))
    except:
        raised = True
    assert_true(raised)
    raised = False
    try:
        _ = reachable_states(0)
    except:
        raised = True
    assert_true(raised)


def main() raises:
    test_states()
    test_collisions()
    test_domain_counts()
    test_malformed()
    require_contract("metallic seven-state carry automaton: exact value equality of ultimately periodic streams")
