from std.testing import assert_true
from mojo_smoke.claims import require_contract
from psc.renewal_certificate import produce, validate_certificate_caps


def main() raises:
    # Actual nonunit PIP specimen, determinant two.
    var sigma: List[List[Int]] = [[1], [0,1,1,2], [0,0,1]]
    var c = produce(sigma, 20000, 100000, 20000000)
    assert_true(len(c.roots) == 6)
    assert_true(len(c.states) == 136)
    assert_true(c.edge_count == 978)
    assert_true(len(c.address_lines) == 844)
    assert_true(c.max_length == 53)
    assert_true(c.max_depth == 10)
    assert_true(c.max_coincidence_depth == 2)
    assert_true(c.expansion_units == 5764)
    assert_true(c.nonproductive_count == 0)
    var noncoinc = 0
    for v in range(len(c.states)):
        assert_true(c.depth[v] >= 0)
        if c.states[v].is_coincidence():
            assert_true(len(c.rows[v]) == 0)
            assert_true(c.coincidence_depth[v] == 0)
        else:
            noncoinc += 1
            assert_true(len(c.rows[v]) > 0)
            assert_true(len(c.cuts[v]) == len(c.rows[v]) + 1)
            assert_true(c.coincidence_depth[v] > 0)
        if c.depth[v] > 0:
            assert_true(c.rows[c.parent[v]][c.ordinal[v]] == v)
            assert_true(c.depth[c.parent[v]] + 1 == c.depth[v])
    assert_true(noncoinc > 0)
    # Caps refuse, rather than issue a false finite certificate.
    var refused = False
    try:
        _ = produce(sigma, 1, 100000, 20000000)
    except:
        refused = True
    assert_true(refused)
    refused = False
    try:
        _ = produce(sigma, 20000, 1, 20000000)
    except:
        refused = True
    assert_true(refused)
    refused = False
    try:
        _ = produce(sigma, 20000, 100000, 1)
    except:
        refused = True
    assert_true(refused)
    # The one-inflation estimate fits (100 * 4 <= 500) but the
    # complete ordered replay exceeds that total work budget.
    refused = False
    try:
        _ = produce(sigma, 20000, 100, 500)
    except:
        refused = True
    assert_true(refused)
    # Exact boundary, and each individual one-short cap. All other caps
    # remain sufficient; no conflation with failure of the theorem.
    var exact = produce(sigma, 69, 53, 5764)
    assert_true(len(exact.states) == 136)
    assert_true(exact.expansion_units == 5764)
    assert_true(exact.max_length == 53)
    assert_true(exact.edge_count == c.edge_count)
    var budgets: List[List[Int]] = [[68,53,5764], [69,52,5764], [69,53,5763]]
    for limits in budgets:
        refused = False
        try:
            _ = produce(sigma, limits[0], limits[1], limits[2])
        except:
            refused = True
        assert_true(refused)
    validate_certificate_caps(99999999, 99999999, 99999999)
    var outside: List[List[Int]] = [[100000000,1,1], [1,100000000,1], [1,1,100000000]]
    for limits in outside:
        refused = False
        try:
            validate_certificate_caps(limits[0], limits[1], limits[2])
        except:
            refused = True
        assert_true(refused)
    # Nonproductive but finite literal control; finiteness alone does not give
    # coincidence (this non-PIP substitution is not a spectral counterexample).
    var identity: List[List[Int]] = [[0],[1],[2]]
    var bad = produce(identity, 100, 10, 1000)
    assert_true(len(bad.states) == 6)
    assert_true(bad.nonproductive_count == 6)
    assert_true(bad.max_coincidence_depth == -1)
    var identity_exact = produce(identity, 3, 2, 12)
    assert_true(identity_exact.expansion_units == 12)
    assert_true(identity_exact.nonproductive_count == 6)
    require_contract("Complete finite ordered renewal certificate with literal row and cut ancestry, caps refuse; finiteness alone does not imply labelled coincidence")
