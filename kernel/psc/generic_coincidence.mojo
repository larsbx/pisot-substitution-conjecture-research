"""Exact literal integral overlap certificates, independent of field/alphabet degree.
State displacement is bottom start minus top start, in full Parikh coordinates.
The finite support is discovered from specified seed packets; no cap gives a verdict.
"""
from std.collections import Dict
from finite_exact.rat_q import Q
from finite_exact.checked_int import checked_add, checked_sub, checked_mul
from substitution_dynamics.substitution import Substitution
from psc.generic_perron import PerronQuotient, poly_equal, checked_poly
from psc.class_a_x_productivity import backwards
from psc.class_a_reversal_certificate import verify_shortest_distance_bounds


def zeros(n: Int) -> List[Int]:
    var x = List[Int]()
    for _ in range(n):
        x.append(0)
    return x^


struct Packet(Copyable, Movable, Equatable, Hashable):
    var top: Int
    var bottom: Int
    var delta: List[Int]

    def __init__(out self, top: Int, bottom: Int, delta: List[Int]):
        self.top = top
        self.bottom = bottom
        self.delta = delta.copy()

    def __eq__(self, other: Packet) -> Bool:
        return self.top == other.top and self.bottom == other.bottom and self.delta == other.delta

    def diagonal(self) -> Bool:
        if self.top != self.bottom:
            return False
        for x in self.delta:
            if x != 0:
                return False
        return True


struct Tables(Copyable, Movable):
    var f: PerronQuotient
    var sigma: Substitution
    var lengths: List[List[Q]]
    var matrix: List[Int]
    var prefixes: List[List[List[Int]]]

    def __init__(out self, f: PerronQuotient, sigma: Substitution, lengths: List[List[Q]], matrix: List[Int], prefixes: List[List[List[Int]]]):
        self.f = f.copy()
        self.sigma = sigma.copy()
        self.lengths = lengths.copy()
        self.matrix = matrix.copy()
        self.prefixes = prefixes.copy()

    @staticmethod
    def checked(modulus: List[Q], lo: Q, hi: Q, images: List[List[Int]], lengths: List[List[Q]], steps: Int = 32) raises -> Tables:
        var f = PerronQuotient.checked(modulus,lo,hi,steps)
        var sigma = Substitution.checked(images)
        if len(lengths) != sigma.size:
            raise Error("length count mismatch")
        var prefix = List[List[List[Int]]]()
        var normalized = List[List[Q]]()
        for a in range(sigma.size):
            var v = f.reduce(lengths[a])
            if f.sign(v) <= 0:
                raise Error("nonpositive tile length")
            normalized.append(v^)
        for a in range(sigma.size):
            var total = List[Q]()
            var p = zeros(sigma.size)
            var track = List[List[Int]]()
            for b in sigma.images[a]:
                track.append(p.copy())
                p[b] = checked_add(p[b],1)
                total = f.add(total,normalized[b])
            if not poly_equal(total,f.beta(normalized[a])):
                raise Error("literal length scaling mismatch")
            prefix.append(track^)
        return Tables(f,sigma,normalized,sigma.incidence(),prefix)

    def shift(self, delta: List[Int]) raises -> List[Q]:
        if len(delta) != self.sigma.size:
            raise Error("invalid Parikh width")
        var w = List[Q]()
        for i in range(len(delta)):
            if delta[i] != 0:
                w = self.f.add(w,self.f.scale(self.lengths[i],delta[i]))
        return w^

    def mass(self, p: Packet) raises -> List[Q]:
        if p.top < 0 or p.top >= self.sigma.size or p.bottom < 0 or p.bottom >= self.sigma.size:
            raise Error("invalid packet label")
        var w = self.shift(p.delta)
        var right = self.f.add(w,self.lengths[p.bottom])
        if self.f.sign(self.f.sub(right,self.lengths[p.top])) > 0:
            right = self.lengths[p.top].copy()
        var left = List[Q]()
        if self.f.sign(w) > 0:
            left = w.copy()
        var h = self.f.sub(right,left)
        if self.f.sign(h) <= 0:
            return List[Q]()
        return h^

    def inflate(self, delta: List[Int]) raises -> List[Int]:
        var n = self.sigma.size
        if len(delta) != n:
            raise Error("invalid Parikh width")
        var v = zeros(n)
        for i in range(n):
            for j in range(n):
                v[i] = checked_add(v[i],checked_mul(self.matrix[i*n+j],delta[j]))
        return v^

    def child(self, p: Packet, inflated: List[Int], i: Int, j: Int) raises -> Packet:
        var d = inflated.copy()
        for a in range(len(d)):
            d[a] = checked_add(d[a],checked_sub(self.prefixes[p.bottom][j][a],self.prefixes[p.top][i][a]))
        return Packet(self.sigma.images[p.top][i],self.sigma.images[p.bottom][j],d)


def find_state(states: List[Packet], p: Packet) -> Int:
    for i in range(len(states)):
        if states[i] == p:
            return i
    return -1


def add_state(mut states: List[Packet], mut ids: Dict[Packet,Int], p: Packet, cap: Int) raises -> Int:
    if p in ids:
        return ids[p]
    if len(states) >= cap:
        raise Error("state cap exhausted: no verdict")
    states.append(p.copy())
    ids[p.copy()] = len(states)-1
    return len(states)-1


def swap_seeds(t: Tables) raises -> List[Packet]:
    """All positive marked intersections of literal ab / ba for a != b."""
    var seeds = List[Packet]()
    var n = t.sigma.size
    for a in range(n):
        for b in range(n):
            if a == b:
                continue
            var top = List[Int]([a,b])
            var bottom = List[Int]([b,a])
            for i in range(2):
                for j in range(2):
                    var d = zeros(n)
                    if j == 1:
                        d[b] += 1
                    if i == 1:
                        d[a] -= 1
                    var p = Packet(top[i],bottom[j],d)
                    if not p.diagonal() and len(t.mass(p)) > 0 and find_state(seeds,p) < 0:
                        seeds.append(p^)
    return seeds^


struct Rows(Copyable, Movable):
    var states: List[Packet]
    var adj: List[List[Int]]
    var ii: List[List[Int]]
    var jj: List[List[Int]]
    var loss_i: List[Int]
    var loss_j: List[Int]
    var mass: List[List[Q]]

    def __init__(out self):
        self.states = List[Packet]()
        self.adj = List[List[Int]]()
        self.ii = List[List[Int]]()
        self.jj = List[List[Int]]()
        self.loss_i = List[Int]()
        self.loss_j = List[Int]()
        self.mass = List[List[Q]]()


def explore(t: Tables, seeds: List[Packet], state_cap: Int, pair_cap: Int) raises -> Rows:
    if state_cap < 0 or pair_cap < 0:
        raise Error("invalid budget")
    var r = Rows()
    var ids = Dict[Packet,Int]()
    for p in seeds:
        if p.diagonal() or len(t.mass(p)) == 0:
            raise Error("invalid strict seed")
        _ = add_state(r.states,ids,p,state_cap)
    var v = 0
    var pairs = 0
    while v < len(r.states):
        var p = r.states[v].copy()
        var h = t.mass(p)
        var scaled = t.inflate(p.delta)
        var row = List[Int]()
        var ii = List[Int]()
        var jj = List[Int]()
        var li = -1
        var lj = -1
        var total = List[Q]()
        for i in range(len(t.sigma.images[p.top])):
            for j in range(len(t.sigma.images[p.bottom])):
                pairs = checked_add(pairs,1)
                if pairs > pair_cap:
                    raise Error("pair cap exhausted: no verdict")
                var c = t.child(p,scaled,i,j)
                var ch = t.mass(c)
                if len(ch) == 0:
                    continue
                total = t.f.add(total,ch)
                if c.diagonal():
                    if li < 0:
                        li = i
                        lj = j
                else:
                    row.append(add_state(r.states,ids,c,state_cap))
                    ii.append(i)
                    jj.append(j)
        if not poly_equal(total,t.f.beta(h)):
            raise Error("subdivision mass mismatch")
        r.adj.append(row^)
        r.ii.append(ii^)
        r.jj.append(jj^)
        r.loss_i.append(li)
        r.loss_j.append(lj)
        r.mass.append(h^)
        v += 1
    return r^


struct Certificate(Copyable, Movable):
    var rows: Rows
    var rank: List[Int]
    var selected: List[Int]
    var depth: Int
    var numerator: Int
    var denominator: Int

    def __init__(out self, rows: Rows, rank: List[Int], selected: List[Int], depth: Int, numerator: Int, denominator: Int):
        self.rows = rows.copy()
        self.rank = rank.copy()
        self.selected = selected.copy()
        self.depth = depth
        self.numerator = numerator
        self.denominator = denominator


struct BlockVectors(Copyable, Movable):
    var retained: List[List[Q]]
    var scaled: List[List[Q]]

    def __init__(out self, var retained: List[List[Q]], var scaled: List[List[Q]]):
        self.retained = retained^
        self.scaled = scaled^


def block_vectors(t: Tables, r: Rows, depth: Int) raises -> BlockVectors:
    var retained = r.mass.copy()
    var scaled = r.mass.copy()
    for _ in range(depth):
        var next = List[List[Q]]()
        for v in range(len(r.states)):
            var h = List[Q]()
            for w in r.adj[v]:
                h = t.f.add(h,retained[w])
            next.append(h^)
            scaled[v] = t.f.beta(scaled[v])
        retained = next^
    return BlockVectors(retained^,scaled^)


def block_compare(t: Tables, b: BlockVectors, num: Int, den: Int) raises -> Bool:
    if num <= 0 or num >= den:
        return False
    for v in range(len(b.retained)):
        var diff = t.f.sub(t.f.scale(b.scaled[v],num),t.f.scale(b.retained[v],den))
        if t.f.sign(diff) < 0:
            return False
    return True


def block_ok(t: Tables, r: Rows, depth: Int, num: Int, den: Int) raises -> Bool:
    if depth < 1 or num <= 0 or num >= den:
        return False
    return block_compare(t,block_vectors(t,r,depth),num,den)


def verify(t: Tables, seeds: List[Packet], c: Certificate, state_cap: Int, pair_cap: Int) raises:
    var r = explore(t,seeds,state_cap,pair_cap)
    if r.states != c.rows.states or r.adj != c.rows.adj or r.ii != c.rows.ii or r.jj != c.rows.jj or r.loss_i != c.rows.loss_i or r.loss_j != c.rows.loss_j or len(r.mass) != len(c.rows.mass):
        raise Error("forged occurrence table")
    for v in range(len(r.mass)):
        if not poly_equal(r.mass[v],c.rows.mass[v]):
            raise Error("forged row mass")
    verify_shortest_distance_bounds(r.adj,c.rank)
    if len(c.selected) != len(r.states) or c.depth < 1 or c.depth > max(1,len(r.states)):
        raise Error("invalid rank domain")
    for v in range(len(r.states)):
        if c.rank[v] >= c.depth:
            raise Error("block too short")
        if c.rank[v] == 0:
            if r.loss_i[v] < 0 or c.selected[v] != -1:
                raise Error("forged exit")
        else:
            var e = c.selected[v]
            if r.loss_i[v] >= 0 or e < 0 or e >= len(r.adj[v]) or c.rank[r.adj[v][e]] != c.rank[v]-1:
                raise Error("non-descending literal witness")
    if not block_ok(t,r,c.depth,c.numerator,c.denominator):
        raise Error("false block inequality")


def produce(t: Tables, seeds: List[Packet], state_cap: Int = 20000, pair_cap: Int = 2000000, den_cap: Int = 1048576) raises -> Certificate:
    var r = explore(t,seeds,state_cap,pair_cap)
    var roots = List[Int]()
    for v in range(len(r.states)):
        if r.loss_i[v] >= 0:
            roots.append(v)
    var rank = backwards(r.adj,roots)
    var selected = List[Int]()
    var depth = 1
    for v in range(len(r.states)):
        if rank[v] < 0:
            raise Error("nonproductive strict support")
        depth = max(depth,checked_add(rank[v],1))
        var chosen = -1
        if rank[v] > 0:
            for e in range(len(r.adj[v])):
                if rank[r.adj[v][e]] == rank[v]-1:
                    chosen = e
                    break
        selected.append(chosen)
    var block = block_vectors(t,r,depth)
    var den = 2
    while den <= den_cap:
        if block_compare(t,block,den-1,den):
            var c = Certificate(r,rank,selected,depth,den-1,den)
            verify(t,seeds,c,state_cap,pair_cap)
            return c^
        den = checked_mul(den,2)
    raise Error("coefficient cap exhausted: no verdict")
