"""Finite supplied strict support; literal position pairs and exact cubic comparisons.
Shift is bottom-minus-top physical displacement (negative of Lean offset).
No global seed completeness or arbitrary PIP coverage is asserted.
"""
from std.collections import Dict
from finite_exact.checked_int import checked_add, checked_mul
from psc.overlap_seed_patch import OverlapState, SeedOverlapTables, interior_overlap, selected_overlap_child
from psc.perron_field3 import CubicElt, cubic_add_checked, cubic_sub_checked, cubic_scale_checked, cubic_mul_beta, sign_at_perron
from psc.class_a_x_productivity import backwards
from psc.class_a_reversal_certificate import verify_shortest_distance_bounds

struct LossRows(Copyable, Movable):
    var adj: List[List[Int]]
    var ii: List[List[Int]]
    var jj: List[List[Int]]
    var loss_i: List[Int]
    var loss_j: List[Int]
    var mass: List[CubicElt]

    def __init__(out self):
        self.adj = List[List[Int]]()
        self.ii = List[List[Int]]()
        self.jj = List[List[Int]]()
        self.loss_i = List[Int]()
        self.loss_j = List[Int]()
        self.mass = List[CubicElt]()

def mass(t: SeedOverlapTables, p: OverlapState) raises -> CubicElt:
    var right = cubic_add_checked(p.shift, t.lengths.at(p.bottom))
    var top = t.lengths.at(p.top)
    if sign_at_perron(t.field, cubic_sub_checked(right, top)) > 0:
        right = top
    var left = CubicElt()
    if sign_at_perron(t.field, p.shift) > 0:
        left = p.shift
    var h = cubic_sub_checked(right, left)
    if sign_at_perron(t.field, h) <= 0:
        return CubicElt()
    return h

def literal_rows(t: SeedOverlapTables, states: List[OverlapState], pair_cap: Int) raises -> LossRows:
    var ids = Dict[OverlapState, Int]()
    var rows = LossRows()
    var pairs = 0
    for v in range(len(states)):
        var p = states[v]
        if p.is_coincidence() or not interior_overlap(t, p) or p in ids:
            raise Error("invalid strict support")
        ids[p] = v
        rows.mass.append(mass(t, p))
    for v in range(len(states)):
        var p = states[v]
        var adj = List[Int]()
        var ii = List[Int]()
        var jj = List[Int]()
        var li = -1
        var lj = -1
        var total = CubicElt()
        for i in range(len(t.sigma[p.top])):
            for j in range(len(t.sigma[p.bottom])):
                pairs = checked_add(pairs, 1)
                if pairs > pair_cap:
                    raise Error("pair cap exhausted: no verdict")
                var c = selected_overlap_child(t, p, i, j)
                var h = mass(t, c)
                if h.is_zero():
                    continue
                total = cubic_add_checked(total, h)
                if c.is_coincidence():
                    if li == -1:
                        li = i
                        lj = j
                else:
                    if c not in ids:
                        raise Error("incomplete positive strict support")
                    adj.append(ids[c])
                    ii.append(i)
                    jj.append(j)
        if total != cubic_mul_beta(t.field, rows.mass[v]):
            raise Error("literal subdivision mass mismatch")
        rows.adj.append(adj^)
        rows.ii.append(ii^)
        rows.jj.append(jj^)
        rows.loss_i.append(li)
        rows.loss_j.append(lj)
    return rows^

struct ContractionCertificate(Copyable, Movable):
    var rows: LossRows
    var rank: List[Int]
    var selected: List[Int]
    var depth: Int
    var numerator: Int
    var denominator: Int

    def __init__(out self, rows: LossRows, rank: List[Int], selected: List[Int], depth: Int, numerator: Int, denominator: Int):
        self.rows = rows.copy()
        self.rank = rank.copy()
        self.selected = selected.copy()
        self.depth = depth
        self.numerator = numerator
        self.denominator = denominator

def block_ok(t: SeedOverlapTables, rows: LossRows, depth: Int, num: Int, den: Int) raises -> Bool:
    if depth < 1 or num <= 0 or num >= den:
        return False
    var retained = rows.mass.copy()
    var scaled = rows.mass.copy()
    for _ in range(depth):
        var next = List[CubicElt]()
        for v in range(len(rows.adj)):
            var h = CubicElt()
            for w in rows.adj[v]:
                h = cubic_add_checked(h, retained[w])
            next.append(h)
            scaled[v] = cubic_mul_beta(t.field, scaled[v])
        retained = next^
    for v in range(len(rows.adj)):
        var difference = cubic_sub_checked(cubic_scale_checked(scaled[v], num), cubic_scale_checked(retained[v], den))
        if sign_at_perron(t.field, difference) < 0:
            return False
    return True

def verify(t: SeedOverlapTables, states: List[OverlapState], c: ContractionCertificate, pair_cap: Int) raises:
    var r = literal_rows(t, states, pair_cap)
    if c.rows.adj != r.adj or c.rows.ii != r.ii or c.rows.jj != r.jj or c.rows.loss_i != r.loss_i or c.rows.loss_j != r.loss_j or c.rows.mass != r.mass:
        raise Error("forged literal occurrence table")
    verify_shortest_distance_bounds(r.adj, c.rank)
    if len(c.selected) != len(states) or c.depth < 1 or c.depth > max(1, len(states)):
        raise Error("invalid witness domain")
    for v in range(len(states)):
        if c.rank[v] >= c.depth:
            raise Error("block too short")
        if c.rank[v] == 0:
            if r.loss_i[v] < 0 or c.selected[v] != -1:
                raise Error("false diagonal exit")
        else:
            var e = c.selected[v]
            if r.loss_i[v] >= 0 or e < 0 or e >= len(r.adj[v]):
                raise Error("missing descending literal edge")
            if c.rank[r.adj[v][e]] != c.rank[v] - 1:
                raise Error("non-descending literal edge")
    if not block_ok(t, r, c.depth, c.numerator, c.denominator):
        raise Error("false block inequality")

def produce(t: SeedOverlapTables, states: List[OverlapState], pair_cap: Int = 20000000, denominator_cap: Int = 1048576) raises -> ContractionCertificate:
    var r = literal_rows(t, states, pair_cap)
    var roots = List[Int]()
    for v in range(len(states)):
        if r.loss_i[v] >= 0:
            roots.append(v)
    var rank = backwards(r.adj, roots)
    var selected = List[Int]()
    var depth = 1
    for v in range(len(states)):
        if rank[v] < 0:
            raise Error("closed nonproductive strict region")
        depth = max(depth, checked_add(rank[v], 1))
        var chosen = -1
        if rank[v] > 0:
            for e in range(len(r.adj[v])):
                if rank[r.adj[v][e]] == rank[v] - 1:
                    chosen = e
                    break
        selected.append(chosen)
    var den = 2
    while den <= denominator_cap:
        if block_ok(t, r, depth, den - 1, den):
            var c = ContractionCertificate(r, rank, selected, depth, den - 1, den)
            verify(t, states, c, pair_cap)
            return c^
        den = checked_mul(den, 2)
    raise Error("rational search cap exhausted: no verdict")
