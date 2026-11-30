"""KLOSW balanced-pair closures for `phi = sigma_k^2`, `sigma_k = (1, 0 1^k 2, 0 0 1)`.

This is the canonical construction of the certificate data that the Lean modules
`PscVerif.BetaFamilyBalancedPairsK1Data` (and the method of
`docs/indexed-kernel-certificates-2026-11-30.md`) re-check by kernel evaluation:

* the seed `(0 y, y 0)`, `y` the first return word of `0` in the fixed word;
* the closure of the seed's irreducible factors under the lifted `phi`, listed
  with the coincidences first and the rest in discovery order;
* for each pair, the indices of its children (the factors of its image);
* a rank witness (rank `0` is a coincidence; rank `r + 1` names a listed child
  of rank `r`), assigned by repeated sweeps that take the first child of least
  rank;
* generation depths and parents, breadth-first from the seed's factors.

The data carry no weight: the kernel re-checks every claim. The Python oracle
`oracles/python/klosw_balanced_pairs.py` recomputes the same packet
independently. A pair that reaches no coincidence, or a closure beyond the
stated cap, raises: it is a refusal, not an inconclusive result.
"""

from std.collections import Dict


@fieldwise_init
struct Pair(Copyable, Movable):
    var u: List[Int]
    var v: List[Int]


struct Packet(Movable):
    var k: Int
    var y: List[Int]
    var pairs: List[Pair]
    var children: List[List[Int]]
    var rank: List[Int]
    var witness: List[Int]
    var seed: List[Int]
    var depth: List[Int]
    var parent: List[Int]

    def __init__(out self, k: Int):
        self.k = k
        self.y = List[Int]()
        self.pairs = List[Pair]()
        self.children = List[List[Int]]()
        self.rank = List[Int]()
        self.witness = List[Int]()
        self.seed = List[Int]()
        self.depth = List[Int]()
        self.parent = List[Int]()


def sigma(k: Int, a: Int) -> List[Int]:
    var out = List[Int]()
    if a == 0:
        out.append(1)
    elif a == 1:
        out.append(0)
        for _ in range(k):
            out.append(1)
        out.append(2)
    else:
        out.append(0)
        out.append(0)
        out.append(1)
    return out^


def square_table(k: Int) -> List[List[Int]]:
    """`phi(a) = sigma_k(sigma_k(a))` for `a = 0, 1, 2`."""
    var table = List[List[Int]]()
    for a in range(3):
        var img = List[Int]()
        for b in sigma(k, a):
            for c in sigma(k, b):
                img.append(c)
        table.append(img^)
    return table^


def image(table: List[List[Int]], w: List[Int]) -> List[Int]:
    var out = List[Int]()
    for a in w:
        for c in table[a]:
            out.append(c)
    return out^


def slice_of(w: List[Int], start: Int, stop: Int) -> List[Int]:
    var out = List[Int]()
    for i in range(start, stop):
        out.append(w[i])
    return out^


def split(u: List[Int], v: List[Int]) raises -> List[Pair]:
    """Cut an aligned pair at every index where the prefix letter counts agree."""
    if len(u) != len(v):
        raise Error("split: unequal lengths")
    var out = List[Pair]()
    var start = 0
    var d0 = 0
    var d1 = 0
    var d2 = 0
    for j in range(len(u)):
        var a = u[j]
        var b = v[j]
        if a < 0 or a > 2 or b < 0 or b > 2:
            raise Error("split: letter outside {0, 1, 2}")
        if a == 0:
            d0 += 1
        elif a == 1:
            d1 += 1
        else:
            d2 += 1
        if b == 0:
            d0 -= 1
        elif b == 1:
            d1 -= 1
        else:
            d2 -= 1
        if d0 == 0 and d1 == 0 and d2 == 0:
            out.append(Pair(slice_of(u, start, j + 1), slice_of(v, start, j + 1)))
            start = j + 1
    return out^


def word_key(w: List[Int]) -> String:
    var s = String()
    for a in w:
        s += String(a)
    return s^


def pair_key(p: Pair) -> String:
    return word_key(p.u) + String("|") + word_key(p.v)


def first_return(table: List[List[Int]]) raises -> List[Int]:
    """`y` with `0 y 0` a prefix of the fixed word of `phi` starting with `0`."""
    var u = List[Int]()
    u.append(0)
    for _ in range(64):
        for i in range(1, len(u)):
            if u[i] == 0:
                return slice_of(u, 1, i)
        u = image(table, u)
    raise Error("first return: no second 0")


def same(u: List[Int], v: List[Int]) -> Bool:
    if len(u) != len(v):
        return False
    for i in range(len(u)):
        if u[i] != v[i]:
            return False
    return True


def certificate(k: Int, cap: Int) raises -> Packet:
    """The closure and its witnesses; raises beyond `cap` pairs."""
    if k < 0:
        raise Error("certificate: k < 0")
    var table = square_table(k)
    var packet = Packet(k)
    packet.y = first_return(table)
    var left = List[Int]()
    left.append(0)
    for a in packet.y:
        left.append(a)
    var right = packet.y.copy()
    right.append(0)
    # Closure in discovery order.
    var seen = Dict[String, Int]()
    var queue = List[Pair]()
    for p in split(left, right):
        var key = pair_key(p)
        if key not in seen:
            seen[key] = len(queue)
            queue.append(p.copy())
    var i = 0
    while i < len(queue):
        if len(queue) > cap:
            raise Error("certificate: closure exceeds the cap")
        var kids = split(image(table, queue[i].u), image(table, queue[i].v))
        for c in kids:
            var key = pair_key(c)
            if key not in seen:
                seen[key] = len(queue)
                queue.append(c.copy())
        i += 1
    # Coincidences first, then the rest, each in discovery order.
    for p in queue:
        if same(p.u, p.v):
            packet.pairs.append(p.copy())
    for p in queue:
        if not same(p.u, p.v):
            packet.pairs.append(p.copy())
    var index = Dict[String, Int]()
    for j in range(len(packet.pairs)):
        index[pair_key(packet.pairs[j])] = j
    var n = len(packet.pairs)
    for j in range(n):
        var row = List[Int]()
        for c in split(image(table, packet.pairs[j].u), image(table, packet.pairs[j].v)):
            row.append(index[pair_key(c)])
        packet.children.append(row^)
    for c in split(left, right):
        packet.seed.append(index[pair_key(c)])
    # Ranks by repeated sweeps; -1 is unassigned.
    for j in range(n):
        packet.rank.append(0 if same(packet.pairs[j].u, packet.pairs[j].v) else -1)
        packet.witness.append(0)
    var changed = True
    while changed:
        changed = False
        for j in range(n):
            if packet.rank[j] == -1:
                var best = -1
                for c in packet.children[j]:
                    if packet.rank[c] != -1 and (best == -1 or packet.rank[c] < packet.rank[best]):
                        best = c
                if best != -1:
                    packet.rank[j] = packet.rank[best] + 1
                    packet.witness[j] = best
                    changed = True
    for j in range(n):
        if packet.rank[j] == -1:
            raise Error("certificate: a pair reaches no coincidence")
    # Depths breadth-first from the seed's factors.
    for _ in range(n):
        packet.depth.append(-1)
        packet.parent.append(0)
    var frontier = List[Int]()
    for s in packet.seed:
        if packet.depth[s] == -1:
            packet.depth[s] = 0
            frontier.append(s)
    while len(frontier) > 0:
        var nxt = List[Int]()
        for f in frontier:
            for c in packet.children[f]:
                if packet.depth[c] == -1:
                    packet.depth[c] = packet.depth[f] + 1
                    packet.parent[c] = f
                    nxt.append(c)
        frontier = nxt^
    for j in range(n):
        if packet.depth[j] == -1:
            raise Error("certificate: a pair is not generated from the seed")
    return packet^


def ints(label: String, v: List[Int]) -> String:
    var s = label
    for a in v:
        s += String(" ") + String(a)
    return s^


def render(packet: Packet) -> String:
    """The canonical text packet read by `tools/make_indexed_certificate.py`."""
    var out = String("klosw-certificate 1\n")
    out += String("k ") + String(packet.k) + String("\n")
    out += String("y ") + word_key(packet.y) + String("\n")
    out += String("pairs ") + String(len(packet.pairs)) + String("\n")
    for p in packet.pairs:
        out += String("p ") + word_key(p.u) + String(" ") + word_key(p.v) + String("\n")
    for row in packet.children:
        out += ints(String("c"), row) + String("\n")
    out += ints(String("rank"), packet.rank) + String("\n")
    out += ints(String("witness"), packet.witness) + String("\n")
    out += ints(String("seed"), packet.seed) + String("\n")
    out += ints(String("depth"), packet.depth) + String("\n")
    out += ints(String("parent"), packet.parent) + String("\n")
    return out^
