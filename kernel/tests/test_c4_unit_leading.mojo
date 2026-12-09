"""Finite literal calibration of the all-degree ordered leading-layer adapter.

Use the existing word counter and literal red implementation. Tensor sums here
are a test-only, bounded coordinate oracle (not a new canonical tensor kernel).
No carrier extraction, degree bound, or C4 claim follows.
"""
from std.testing import assert_true, assert_false, assert_equal
from finite_exact.checked_int import checked_add, checked_mul
from finite_linear_algebra.mat3 import Mat3
from mojo_smoke.claims import require_contract
from psc.binomial_pairs import scattered_count, thue_morse_block
from psc.defect_degree import first_defect_degree, DEGREE_FIVE_PLUS
from psc.bpa import apply_substitution, decompose, substitution_incidence
from psc.pisot import is_pip
from psc.words import Pair, is_zero, k2

def width(d: Int) -> Int:
    var n = 1
    for _ in range(d):
        n *= 3
    return n

def word_of_index(code: Int, d: Int) -> List[Int]:
    var w = List[Int](length=d, fill=0)
    var r = code
    for j in range(d - 1, -1, -1):
        w[j] = r % 3
        r //= 3
    return w^

def delta(p: Pair, x: List[Int]) raises -> Int:
    return scattered_count(p.u, x) - scattered_count(p.v, x)

def check_leading(sigma: List[List[Int]], p: Pair, d: Int) raises:
    assert_true(1 <= d and d <= 5)
    var m = Mat3(substitution_incidence(sigma))
    for r in range(d):
        for j in range(width(r)):
            assert_equal(delta(p, word_of_index(j, r)), 0)
    var q = Pair(apply_substitution(sigma, p.u), apply_substitution(sigma, p.v))
    var w = List[Int](capacity=width(d))
    var nonzero = False
    for j in range(width(d)):
        var a = delta(p, word_of_index(j, d))
        w.append(a)
        nonzero = nonzero or a != 0
    assert_true(nonzero)
    for i in range(width(d)):
        var x = word_of_index(i, d)
        var s = 0
        for j in range(width(d)):
            var y = word_of_index(j, d)
            var coeff = 1
            for z in range(d):
                coeff = checked_mul(coeff, m.at(x[z], y[z]))
            s = checked_add(s, checked_mul(w[j], coeff))
        assert_equal(delta(q, x), s)

def test_units_and_high_degrees() raises:
    # Actual irreducible Pisot units of both signs; cyclic and S3 cubics
    # (discriminants 49 and -23 checked by the independent oracle).
    var plus: List[List[Int]] = [[0,1],[1,2],[0,2,1]]
    var minus: List[List[Int]] = [[1],[0,2],[0,2,2]]
    var mplus = Mat3(substitution_incidence(plus))
    var mminus = Mat3(substitution_incidence(minus))
    assert_true(is_pip(mplus))
    assert_true(is_pip(mminus))
    assert_equal(mplus.det(), 1)
    assert_equal(mminus.det(), -1)
    for k in range(1, 5):
        var p = Pair(thue_morse_block(k, 0), thue_morse_block(k, 1))
        check_leading(plus, p, k + 1)
        check_leading(minus, p, k + 1)
    var t = Pair(thue_morse_block(4,0), thue_morse_block(4,1))
    assert_equal(first_defect_degree(t), DEGREE_FIVE_PLUS)
    assert_equal(delta(t,[0,1,0,1,0]),64)
    # Reducible, singular and non-Pisot inputs are legal for the raw identity,
    # but NOT for the Pisot-unit spectral conclusion.
    var ident: List[List[Int]] = [[0],[1],[2]]
    var singular: List[List[Int]] = [[0,1],[0,1],[2]]
    var nonpisot: List[List[Int]] = [[1],[2],[0,0,1]]
    assert_false(is_pip(Mat3(substitution_incidence(ident))))
    assert_false(is_pip(Mat3(substitution_incidence(singular))))
    assert_false(is_pip(Mat3(substitution_incidence(nonpisot))))
    check_leading(ident,t,5)
    check_leading(singular,t,5)
    check_leading(nonpisot,t,5)

def test_occurrence_inventory() raises:
    var sigma: List[List[Int]] = [[0,1],[1,2],[0,2,1]]
    var p = Pair([0,2,2],[2,2,0])
    var u = apply_substitution(sigma,p.u)
    var v = apply_substitution(sigma,p.v)
    var red = decompose(u,v)
    assert_equal(len(red),4)
    assert_equal(red[0],Pair([0],[0]))
    assert_equal(red[1],Pair([1,0,2],[2,1,0]))
    assert_equal(red[2],red[1])
    assert_equal(red[3],Pair([1],[1]))
    var swapped = decompose(v,u)
    assert_equal(len(swapped),len(red))
    var sum = List[Int](length=9,fill=0)
    var top = List[Int]()
    var bottom = List[Int]()
    for i in range(len(red)):
        assert_equal(swapped[i],Pair(red[i].v.copy(),red[i].u.copy()))
        top.extend(red[i].u.copy())
        bottom.extend(red[i].v.copy())
        var kv = k2(red[i])
        for j in range(9):
            sum[j] = checked_add(sum[j],kv[j])
    assert_equal(top,u)
    assert_equal(bottom,v)
    assert_equal(sum,k2(Pair(u.copy(),v.copy())))
    assert_false(is_zero(k2(red[1])))
    # Dropping one repeated occurrence changes the vector. Moving a
    # diagonal child preserves the vector sum but changes the ordered path.
    var omitted = List[Int](length=9,fill=0)
    for i in range(len(red)):
        if i != 2:
            var z = k2(red[i])
            for j in range(9):
                omitted[j] = checked_add(omitted[j],z[j])
    assert_false(omitted == sum)
    var reordered = List[Int]()
    for i in [1,0,2,3]:
        reordered.extend(red[i].u.copy())
    assert_false(reordered == u)

def main() raises:
    test_units_and_high_degrees()
    test_occurrence_inventory()
    require_contract("C4 raw L0 finite controls: exact ordered coefficients through actual first degree 5, unit determinants +/-1, singular/reducible/non-Pisot raw-word inputs, repeated red children, omitted occurrence and reordered literal path refusal; no strict-carrier or C4 claim")
