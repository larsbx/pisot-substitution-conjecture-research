"""KLOSW balanced-pair closures for sigma_k^2 (`psc.klosw_balanced_pairs`).

Pinned here:

* the closure sizes 515, 131, 63, 51, 51, 51 for k = 1, ..., 6, the sizes of
  the Lean certificates (`K1.cert1`, `Data.cert2` ... `Data.cert6`);
* for k = 1: the seed word y = 121, the longest component 4872, rank at most 2,
  depth at most 15, one seed factor, 16577 child indices;
* the witnesses satisfy the conditions the Lean indexed checkers re-check: each
  listed child list is the factorisation of the image, rank 0 is a
  coincidence, rank r + 1 names a listed child of rank r, depth 0 is a seed
  factor and depth e + 1 names a parent of depth e listing the pair;
* a cap below the closure size raises.

`kernel/klosw_certificate.mojo 1` is byte-identical to the committed packet
`tools/data/klosw-certificate-k1.txt` (checked in CI) and to the independent
Python oracle `oracles/python/klosw_balanced_pairs.py` (tests/test_klosw_oracle.py).
"""

from std.testing import assert_equal, assert_true

from mojo_smoke.claims import require_contract
from psc.klosw_balanced_pairs import Packet, certificate, image, split, square_table, same


def contains(v: List[Int], x: Int) -> Bool:
    for a in v:
        if a == x:
            return True
    return False


def check_witnesses(p: Packet) raises:
    var table = square_table(p.k)
    var n = len(p.pairs)
    for i in range(n):
        var kids = split(image(table, p.pairs[i].u), image(table, p.pairs[i].v))
        assert_equal(len(kids), len(p.children[i]))
        for j in range(len(kids)):
            var c = p.children[i][j]
            assert_true(same(kids[j].u, p.pairs[c].u) and same(kids[j].v, p.pairs[c].v))
        if p.rank[i] == 0:
            assert_true(same(p.pairs[i].u, p.pairs[i].v))
        else:
            assert_true(contains(p.children[i], p.witness[i]))
            assert_equal(p.rank[p.witness[i]], p.rank[i] - 1)
        if p.depth[i] == 0:
            assert_true(contains(p.seed, i))
        else:
            assert_equal(p.depth[p.parent[i]], p.depth[i] - 1)
            assert_true(contains(p.children[p.parent[i]], i))


def test_sizes() raises:
    var expected = List[Int]()
    expected.append(515)
    expected.append(131)
    expected.append(63)
    expected.append(51)
    expected.append(51)
    expected.append(51)
    for k in range(1, 7):
        var p = certificate(k, 20000)
        assert_equal(len(p.pairs), expected[k - 1])
        check_witnesses(p)


def test_k1() raises:
    var p = certificate(1, 20000)
    assert_equal(len(p.y), 3)
    assert_equal(p.y[0], 1)
    assert_equal(p.y[1], 2)
    assert_equal(p.y[2], 1)
    var longest = 0
    var kids = 0
    var max_rank = 0
    var max_depth = 0
    for i in range(len(p.pairs)):
        if len(p.pairs[i].u) > longest:
            longest = len(p.pairs[i].u)
        kids += len(p.children[i])
        if p.rank[i] > max_rank:
            max_rank = p.rank[i]
        if p.depth[i] > max_depth:
            max_depth = p.depth[i]
    assert_equal(longest, 4872)
    assert_equal(kids, 16577)
    assert_equal(max_rank, 2)
    assert_equal(max_depth, 15)
    assert_equal(len(p.seed), 1)


def test_cap_refuses() raises:
    var raised = False
    try:
        _ = certificate(1, 100)
    except:
        raised = True
    assert_true(raised)


def main() raises:
    test_sizes()
    test_k1()
    test_cap_refuses()
    require_contract("KLOSW balanced-pair closures of sigma_k^2: sizes and indexed witnesses for k = 1..6")
