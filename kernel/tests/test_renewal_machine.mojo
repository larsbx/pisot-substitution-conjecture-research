"""Signed guard boundaries used by the ordered renewal certificate."""
from std.testing import assert_equal, assert_true
from finite_exact.checked_int import checked_add, checked_mul
from mojo_smoke.claims import require_contract


def refuse_product(a: Int, b: Int) raises:
    var refused = False
    try:
        _ = checked_mul(a, b)
    except:
        refused = True
    assert_true(refused)


def refuse_sum(a: Int, b: Int) raises:
    var refused = False
    try:
        _ = checked_add(a, b)
    except:
        refused = True
    assert_true(refused)


def main() raises:
    assert_equal(Int.MAX, 9223372036854775807)
    assert_equal(checked_mul(Int.MIN, 1), Int.MIN)
    assert_equal(checked_mul(Int.MIN, 0), 0)
    assert_equal(checked_mul(1, Int.MIN), Int.MIN)
    assert_equal(checked_mul(Int.MIN // 2, 2), Int.MIN)
    assert_equal(checked_mul(-3037000499, -3037000499), 9223372030926249001)
    assert_equal(checked_add(Int.MAX, Int.MIN), -1)
    assert_equal(checked_add(Int.MIN + 1, -1), Int.MIN)
    assert_equal(checked_add(Int.MAX - 1, 1), Int.MAX)
    refuse_product(Int.MIN, -1)
    refuse_product(-1, Int.MIN)
    refuse_product(Int.MAX, 2)
    refuse_product(Int.MIN, Int.MIN)
    refuse_product(-3037000500, -3037000500)
    refuse_product(99999999, Int.MAX)
    refuse_sum(Int.MAX, 1)
    refuse_sum(Int.MIN, -1)
    assert_equal(checked_mul(33333333, 3), 99999999)
    assert_true(checked_mul(33333334, 3) > 99999999)
    assert_equal(checked_add(3, checked_mul(99999999, 100000000)), 9999999900000003)
    require_contract("Renewal v1 signed guard limits, unsigned magnitude of MIN, and exact eight-digit cap arithmetic")
