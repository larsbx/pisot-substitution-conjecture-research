"""Literal padded rectangles on {0,1,2}: exact bounded census for PaddedRectangleDraft.lean.

A rectangle is four positive words u[i][j] (row i, column j), stored row-major as u[2i+j]. Its loop is
u00 u10^-1 u11 u01^-1 in the free group. A substitution sigma pads the rectangle when
sigma(u_ij) = l_i u_ij r_j literally. #689's `no_branched_padded_rectangle` says that, when the
incidence of sigma has irreducible characteristic polynomial and |det| > 1, no padded rectangle is
branched (row heads differ and column lasts differ). The census checks every padded rectangle of
words through a length bound, and, as a sensitivity control, runs the same search on substitutions
failing those hypotheses. Free-group letters are signed: a -> a + 1, a^-1 -> -(a + 1).
"""

from std.collections import Dict
from finite_exact.checked_int import checked_add


def words(max_len: Int, min_len: Int = 0) -> List[List[Int]]:
    """Ternary words of length min_len..max_len, by length, then lexicographically."""
    var out = List[List[Int]]()
    for k in range(min_len, max_len + 1):
        var total = 1
        for _ in range(k):
            total *= 3
        for n in range(total):
            var w = List[Int](length=k, fill=0)
            var m = n
            for i in range(k - 1, -1, -1):
                w[i] = m % 3
                m //= 3
            out.append(w^)
    return out^


def code(w: List[Int], start: Int, stop: Int) -> Int:
    """Injective code of the factor w[start:stop] (base 4, digits a + 1)."""
    var c = 0
    for i in range(stop - 1, start - 1, -1):
        c = c * 4 + w[i] + 1
    return c


def _push(mut stack: List[Int], x: Int):
    if len(stack) > 0 and stack[len(stack) - 1] == -x:
        _ = stack.pop()
    else:
        stack.append(x)


def _push_pos(mut stack: List[Int], w: List[Int]):
    for a in w:
        _push(stack, a + 1)


def _push_inv(mut stack: List[Int], w: List[Int]):
    for i in range(len(w) - 1, -1, -1):
        _push(stack, -(w[i] + 1))


def loop(u: List[List[Int]]) -> List[Int]:
    """Reduced signed word of u00 u10^-1 u11 u01^-1."""
    var s = List[Int]()
    _push_pos(s, u[0])
    _push_inv(s, u[2])
    _push_pos(s, u[3])
    _push_inv(s, u[1])
    return s^


def conjugated_loop(l: List[Int], u: List[List[Int]]) -> List[Int]:
    """Reduced signed word of l loop(u) l^-1."""
    var s = List[Int]()
    _push_pos(s, l)
    for x in loop(u):
        _push(s, x)
    _push_inv(s, l)
    return s^


def _eq_slice(a: List[Int], a0: Int, b: List[Int], b0: Int, n: Int) -> Bool:
    for i in range(n):
        if a[a0 + i] != b[b0 + i]:
            return False
    return True


def factors(u: List[List[Int]]) -> Bool:
    """Literal factorization u[i][j] = p[i] + q[j], by trying every cut of u00."""
    ref a = u[0]
    ref b = u[1]
    ref c = u[2]
    ref d = u[3]
    for k in range(len(a) + 1):
        var tail = len(a) - k
        if k > len(b) or not _eq_slice(a, 0, b, 0, k):
            continue
        if len(c) < tail or not _eq_slice(a, k, c, len(c) - tail, tail):
            continue
        var p1 = len(c) - tail
        if len(d) == p1 + len(b) - k and _eq_slice(d, 0, c, 0, p1) and _eq_slice(d, p1, b, k, len(b) - k):
            return True
    return False


def _head(w: List[Int]) -> Int:
    return w[0] if len(w) > 0 else -1


def _last(w: List[Int]) -> Int:
    return w[len(w) - 1] if len(w) > 0 else -1


def branched(u: List[List[Int]]) -> Bool:
    return (_head(u[0]) != _head(u[1]) and _head(u[2]) != _head(u[3])
            and _last(u[0]) != _last(u[2]) and _last(u[1]) != _last(u[3]))


def nonempty(u: List[List[Int]]) -> Bool:
    for w in u:
        if len(w) == 0:
            return False
    return True


def subst(images: List[List[Int]], w: List[Int]) -> List[Int]:
    var out = List[Int]()
    for a in w:
        for x in images[a]:
            out.append(x)
    return out^


def power(images: List[List[Int]], n: Int) -> List[List[Int]]:
    var out = images.copy()
    for _ in range(n - 1):
        var nxt = List[List[Int]]()
        for w in out:
            nxt.append(subst(images, w))
        out = nxt^
    return out^


def irreducible_nonunit(images: List[List[Int]]) -> Bool:
    """Incidence characteristic polynomial irreducible over Q and |det| > 1."""
    var m = List[Int](length=9, fill=0)  # m[3b + a] = count of b in sigma(a)
    for a in range(3):
        for b in images[a]:
            m[3 * b + a] += 1
    var tr = m[0] + m[4] + m[8]
    var m2 = (m[0] * m[4] - m[1] * m[3]) + (m[0] * m[8] - m[2] * m[6]) + (m[4] * m[8] - m[5] * m[7])
    var det = (m[0] * (m[4] * m[8] - m[5] * m[7]) - m[1] * (m[3] * m[8] - m[5] * m[6])
               + m[2] * (m[3] * m[7] - m[4] * m[6]))
    var ad = det if det >= 0 else -det
    if ad <= 1:
        return False
    # A monic integer cubic is reducible over Q iff it has an integer root, which divides det.
    for d in range(1, ad + 1):
        if ad % d != 0:
            continue
        for r in [d, -d]:
            if r * r * r - tr * r * r + m2 * r - det == 0:
                return False
    return True


@fieldwise_init
struct Pad(Copyable, Movable):
    var word: Int  # index into the search words
    var l: Int
    var r: Int


struct PadIndex(Movable):
    """The padded words of one substitution, indexed by left and by right pad."""
    var pads: List[Pad]
    var by_l: Dict[Int, List[Int]]
    var by_r: Dict[Int, List[Int]]

    def __init__(out self, images: List[List[Int]], search: List[List[Int]]) raises:
        self.pads = List[Pad]()
        self.by_l = Dict[Int, List[Int]]()
        self.by_r = Dict[Int, List[Int]]()
        for wi in range(len(search)):
            ref w = search[wi]
            var image = subst(images, w)
            for k in range(len(image) - len(w) + 1):
                if _eq_slice(image, k, w, 0, len(w)):
                    var i = len(self.pads)
                    var p = Pad(wi, code(image, 0, k), code(image, k + len(w), len(image)))
                    if p.l not in self.by_l:
                        self.by_l[p.l] = List[Int]()
                    self.by_l[p.l].append(i)
                    if p.r not in self.by_r:
                        self.by_r[p.r] = List[Int]()
                    self.by_r[p.r].append(i)
                    self.pads.append(p^)


def _rect(search: List[List[Int]], a: Int, b: Int, c: Int, d: Int) -> List[List[Int]]:
    return [search[a].copy(), search[b].copy(), search[c].copy(), search[d].copy()]


@fieldwise_init
struct Tally(Copyable, Movable):
    var found: Int
    var nonempty: Int
    var branched_nonempty: Int  # first hit only: 0 or 1 when stopping early


def search_padded(images: List[List[Int]], search: List[List[Int]], stop_at_branch: Bool) raises -> Tally:
    """Walk every padded rectangle (u00, u01 | u10, u11) in the order of the Python oracle.

    Without stop_at_branch it asserts each one has a trivial loop, factors and is not branched.
    With it, it stops at the first branched rectangle of four nonempty words, asserting its loop is
    nontrivial and that it does not factor.
    """
    var ix = PadIndex(images, search)
    var t = Tally(0, 0, 0)
    for i0 in range(len(ix.pads)):
        ref p0 = ix.pads[i0]
        for i1 in ix.by_l[p0.l]:
            ref p1 = ix.pads[i1]
            for i2 in ix.by_r[p0.r]:
                ref p2 = ix.pads[i2]
                if p2.l not in ix.by_l:
                    continue
                for i3 in ix.by_l[p2.l]:
                    ref p3 = ix.pads[i3]
                    if p3.r != p1.r:
                        continue
                    var u = _rect(search, p0.word, p1.word, p2.word, p3.word)
                    t.found = checked_add(t.found, 1)
                    if nonempty(u):
                        t.nonempty = checked_add(t.nonempty, 1)
                    if stop_at_branch:
                        if branched(u) and nonempty(u):
                            if len(loop(u)) == 0 or factors(u):
                                raise Error("branched padded rectangle with a trivial loop")
                            t.branched_nonempty = 1
                            return t^
                    elif len(loop(u)) != 0 or not factors(u) or branched(u):
                        raise Error("padded rectangle under the hypotheses fails to factor")
    return t^
