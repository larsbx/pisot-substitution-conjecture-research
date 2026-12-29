"""Exact integral lift of the physical cubic overlap carrier.
Native delta is top-minus-bottom, hence the negative physical shift.
Cramer's rule refuses nonintegral and singular lifts; checked intermediates
refuse overflow. No hull or seed realizability is inferred.
"""
from finite_exact.checked_int import checked_add, checked_sub, checked_mul, checked_neg
from psc.perron_field3 import CubicElt, TileLengths3, cubic_add_checked, cubic_scale_checked
from psc.overlap_seed_patch import OverlapState, SeedOverlapTables, selected_overlap_child
from psc.best_peres_contraction import ContractionCertificate, verify

def det(a: CubicElt, b: CubicElt, c: CubicElt) raises -> Int:
    return checked_add(
        checked_sub(
            checked_mul(a.a0, checked_sub(checked_mul(b.a1,c.a2), checked_mul(b.a2,c.a1))),
            checked_mul(b.a0, checked_sub(checked_mul(a.a1,c.a2), checked_mul(a.a2,c.a1)))),
        checked_mul(c.a0, checked_sub(checked_mul(a.a1,b.a2), checked_mul(a.a2,b.a1))))

def native_delta(lengths: TileLengths3, shift: CubicElt) raises -> List[Int]:
    var a = lengths.l0
    var b = lengths.l1
    var c = lengths.l2
    var d = det(a,b,c)
    if d == 0:
        raise Error("singular length map")
    var z = cubic_scale_checked(shift,-1)
    var n = List[Int]([det(z,b,c),det(a,z,c),det(a,b,z)])
    var result = List[Int]()
    var check = CubicElt()
    for i in range(3):
        # Guard INT_MIN / -1 via checked negation.
        var k = n[i]
        if d == -1:
            result.append(checked_neg(k))
        else:
            if k % d != 0:
                raise Error("off integral length lattice")
            result.append(k // d)
        check = cubic_add_checked(check,cubic_scale_checked(lengths.at(i),result[i]))
    if check != z:
        raise Error("integral lift reconstruction mismatch")
    return result^

def literal_delta(t: SeedOverlapTables, p: OverlapState, delta: List[Int], i: Int, j: Int) raises -> List[Int]:
    # selected_overlap_child also validates both addresses.
    _ = selected_overlap_child(t,p,i,j)
    if len(delta) != 3:
        raise Error("bad residual dimension")
    var out = List[Int]([0,0,0])
    for a in range(3):
        for x in t.sigma[a]:
            out[x] = checked_add(out[x],delta[a])
    for k in range(i):
        var x = t.sigma[p.top][k]
        out[x] = checked_add(out[x],1)
    for k in range(j):
        var x = t.sigma[p.bottom][k]
        out[x] = checked_sub(out[x],1)
    return out^

def lift_certificate(t: SeedOverlapTables, states: List[OverlapState], c: ContractionCertificate, pair_cap: Int = 20000000) raises -> List[List[Int]]:
    # This rebuilds the full Cartesian rows and checks multiplicity/ranks/block.
    verify(t,states,c,pair_cap)
    var lifts = List[List[Int]]()
    for p in states:
        lifts.append(native_delta(t.lengths,p.shift))
    for v in range(len(states)):
        for e in range(len(c.rows.adj[v])):
            var dst = c.rows.adj[v][e]
            var r = literal_delta(t,states[v],lifts[v],c.rows.ii[v][e],c.rows.jj[v][e])
            if r != lifts[dst]:
                raise Error("literal integral child mismatch")
        if c.rows.loss_i[v] >= 0:
            var r = literal_delta(t,states[v],lifts[v],c.rows.loss_i[v],c.rows.loss_j[v])
            if r != List[Int]([0,0,0]):
                raise Error("diagonal loss has nonzero native residual")
    return lifts^
