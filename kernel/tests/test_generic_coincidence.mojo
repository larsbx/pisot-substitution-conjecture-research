from std.testing import assert_true
from finite_exact.rat_q import Q
from psc.exact import q_poly, q_string
from psc.generic_perron import PerronQuotient, poly_equal
from psc.generic_coincidence import Tables, Packet, Certificate, zeros, swap_seeds, produce, verify
from mojo_smoke.claims import require_contract


def multinacci(n: Int) raises -> Tables:
    var p = List[Int]()
    var images = List[List[Int]]()
    var lengths = List[List[Q]]()
    for i in range(n):
        p.append(-1)
        if i+1 < n:
            images.append([0,i+1])
        else:
            images.append([0])
        var q = List[Int]()
        for _ in range(i):
            q.append(-1)
        q.append(1)
        lengths.append(q_poly(q))
    p.append(1)
    return Tables.checked(q_poly(p),Q.one(),Q.from_int(2),images,lengths,40)


def ints(xs: List[Int]) -> String:
    var out = String("[")
    for i in range(len(xs)):
        if i > 0:
            out += ","
        out += String(xs[i])
    return out + "]"


def rationals(xs: List[Q]) -> String:
    var out = String("[")
    for i in range(len(xs)):
        if i > 0:
            out += ","
        out += "\"" + q_string(xs[i]) + "\""
    return out + "]"


def emit(name: String, t: Tables, seeds: List[Packet], c: Certificate):
    var words = String("[")
    var lengths = String("[")
    var seed_data = String("[")
    for a in range(t.sigma.size):
        if a > 0:
            words += ","
            lengths += ","
        words += ints(t.sigma.images[a])
        lengths += rationals(t.lengths[a])
    for i in range(len(seeds)):
        if i > 0:
            seed_data += ","
        seed_data += "[" + String(seeds[i].top) + "," + String(seeds[i].bottom) + "," + ints(seeds[i].delta) + "]"
    print("FIELD|" + name + "|[" + rationals(t.f.modulus) + ",\"" + q_string(t.f.lo) + "\",\"" + q_string(t.f.hi) + "\"," + words + "]," + lengths + "]," + seed_data + "]]")
    print("CASE|" + name + "|" + ints([len(seeds),len(c.rows.states),c.depth,c.numerator,c.denominator]))
    for v in range(len(c.rows.states)):
        var s = c.rows.states[v].copy()
        var mass = String("[")
        for k in range(len(c.rows.mass[v])):
            if k > 0:
                mass += ","
            mass += "\"" + q_string(c.rows.mass[v][k]) + "\""
        mass += "]"
        var edges = String("[")
        for e in range(len(c.rows.adj[v])):
            if e > 0:
                edges += ","
            edges += ints([c.rows.adj[v][e],c.rows.ii[v][e],c.rows.jj[v][e]])
        edges += "]"
        print("ROW|" + name + "|[" + String(v) + "," + String(s.top) + "," + String(s.bottom) + "," + ints(s.delta) + "," + mass + "," + edges + "," + ints([c.rows.loss_i[v],c.rows.loss_j[v]]) + "," + String(c.rank[v]) + "," + String(c.selected[v]) + "]")


def main() raises:
    for n in List[Int]([2,3,4,5,10]):
        var t = multinacci(n)
        var b = q_poly([0,1])
        assert_true(poly_equal(t.f.mul(b,t.f.inverse(b)),q_poly([1])))
        var seeds = swap_seeds(t)
        var c = produce(t,seeds)
        verify(t,seeds,c,20000,2000000)
        emit(String(n),t,seeds,c)
        assert_true(len(c.rows.states)>0)
        var refused = False
        try:
            _ = produce(t,seeds,0,2000000)
        except:
            refused = True
        assert_true(refused)
        c.rank[0] = -1
        refused = False
        try:
            verify(t,seeds,c,20000,2000000)
        except:
            refused = True
        assert_true(refused)
    var nonunit = Tables.checked(q_poly([-2,-2,-2,1]),Q.from_int(2),Q.from_int(3),[[1],[0,1,1,2],[0,0,1]], [q_poly([1]),q_poly([0,1]),q_poly([-1,-2,1])],40)
    var seeds = swap_seeds(nonunit)
    var c = produce(nonunit,seeds)
    emit("nonunit",nonunit,seeds,c)
    verify(nonunit,seeds,c,20000,2000000)
    var refused = False
    c.rows.adj[0].append(0)
    try:
        verify(nonunit,seeds,c,20000,2000000)
    except:
        refused = True
    assert_true(refused)
    refused = False
    try:
        _ = produce(nonunit,[Packet(0,0,[1,0,0])])
    except:
        refused = True
    assert_true(refused)
    refused = False
    var nonproductive = Tables.checked(q_poly([-2,1]),Q.one(),Q.from_int(3),[[0,0],[1,1]],[q_poly([1]),q_poly([1])])
    try:
        _ = produce(nonproductive,[Packet(0,1,zeros(2))])
    except:
        refused = True
    assert_true(refused)
    var reducible = PerronQuotient.checked(q_poly([6,-5,1]),Q.one(),Q(5,2))
    refused = False
    try:
        _ = reducible.inverse(q_poly([-2,1]))
    except:
        refused = True
    assert_true(refused)
    require_contract("degree-generic finite exact integral literal overlap and contraction certificates")
