"""Exact upper bounds for the size of the box graph of Proposition V.

docs/ppvc-effective-depth-bound-2026-12-16.md, Lemmas 1 and 2. Every vertex
(i, j, t) of the box graph has |t| < l_max and |sigma_k(t)| <= A_k, with
A_k = max(C_k / (1 - |beta_k|), sum_m R_m |sigma_k(l_m)|) and R_m the radii
of a box that holds every start vertex (`start_box`). Counting the integral
offsets in that cylinder gives

    N_box = 9 prod_m (2 floor(R'_m) + 1),   R'_m = |theta_m| l_max + sum_k |sigma_k(theta_m)| A_k,
    N_vol = 9 vol(K+) / covol(Lambda),

K+ being the cylinder enlarged by one fundamental cell. No spectral input is
used: a closure larger than N = min(N_box, N_vol) is a kernel defect, never a
verdict, and `CheckedVerdict` raises on it. That the number of overlaps bounds
the first coincidence depth is Akiyama--Lee, "Algorithm for determining pure
pointedness of self-affine tilings", Lemmas 3.2 and 3.9; what is computed here
is an explicit constant for the cubic box graph.

Exactness. Every quantity is a rational upper bound of a real one, from the
exact sign tests of `psc.vertex_coincidence`. The covolume is |det G| (halved
for a complex pair) with det(G)^2 = disc(chi) det(L)^2, L the lengths in the
basis 1, beta, beta^2; it is bounded below by a rational whose square is
checked, and pi < 355/113.

The cylinder data is assembled here rather than taken out of `box_radii`:
accepted evidence binds that file's digest, so it stays as it is.
"""

from finite_exact.rat_q import Q, q_abs, q_max, q_min
from psc.exact import midpoint, q_floor_abs, q_int, q_poly, require_q
from psc.field3 import discriminant, lift, qf_add, qf_mul, qf_scale, qf_sub
from psc.overlap_contracting import digit_set
from psc.overlap_seed_patch import SeedOverlapTables, build_seed_overlap_tables
from psc.vertex_coincidence import (
    ConjugateRoots,
    VertexCoincidenceVerdict,
    _inverse3,
    _trace,
    decide_vertex_coincidence_from,
    length_matrix,
)

comptime BOUND_STEPS = 20


def dual_basis(chi: List[Q], lengths: List[List[Q]]) raises -> List[List[Q]]:
    """The trace-dual basis `theta_m` of the lengths: `w_m = Tr(theta_m <l, w>)`."""
    var gram = List[List[Q]]()
    for a in range(3):
        var row = List[Q]()
        for b in range(3):
            row.append(_trace(chi, qf_mul(chi, lengths[a], lengths[b])))
        gram.append(row^)
    var inverse = _inverse3(gram)
    var out = List[List[Q]]()
    for m in range(3):
        var theta = q_poly([0])
        for b in range(3):
            theta = qf_add(theta, qf_scale(lengths[b], inverse[m][b]))
        out.append(theta^)
    return out^


def largest(roots: ConjugateRoots, k: Int, xs: List[List[Q]]) raises -> Q:
    """A rational upper bound of `max |sigma_k(x)|` over `xs`."""
    if len(xs) == 0:
        raise Error("box size bound: maximum over an empty set")
    var out = roots.upper(k, xs[0], BOUND_STEPS)
    for i in range(1, len(xs)):
        out = q_max(out, roots.upper(k, xs[i], BOUND_STEPS))
    return out^


def start_box(tables: SeedOverlapTables, radii: List[Int]) raises -> List[Int]:
    """Radii of a box holding every offset of `box_start_states(tables, radii)`.

    That start set obeys `radii` on two coordinates only. On the third, `z`, it
    takes the whole slab `|<l, w>| < l_max`, so `|w_z| l_z < l_max + sum_{m != z}
    R_m l_m`; the least such integer bound is found by exact sign tests."""
    var roots = ConjugateRoots(tables)
    var z = 0  # the coordinate `box_start_states` solves for
    for m in range(1, 3):
        if radii[m] > radii[z]:
            z = m
    var out = radii.copy()
    for longest in range(3):
        var reach = lift(tables.lengths.at(longest))
        for m in range(3):
            if m != z:
                reach = qf_add(reach, qf_scale(lift(tables.lengths.at(m)), q_int(radii[m])))
        # raise out[z] until (out[z] + 1) l_z >= reach
        while roots.sign_at(0, qf_sub(qf_scale(lift(tables.lengths.at(z)), q_int(out[z] + 1)), reach)) < 0:
            out[z] += 1
    return out^


struct BoxSizeBound(Copyable, Movable):
    """`box` and `volume` are integers bounding the number of box vertices."""

    var box: Q
    var volume: Q

    def __init__(out self, tables: SeedOverlapTables, box: List[Int]) raises:
        """Bounds the closure of any start set whose offsets satisfy `|w_m| <= box[m]`."""
        var roots = ConjugateRoots(tables)
        var ks = roots.contracting()
        var pair = roots.is_complex
        var lengths = List[List[Q]]()
        for a in range(3):
            lengths.append(lift(tables.lengths.at(a)))
        var digits = List[List[Q]]()
        for d in digit_set(tables):
            digits.append(lift(d))
        var theta = dual_basis(roots.chi, lengths)
        var lmax = largest(roots, 0, lengths)

        var cylinder = List[Q]()  # A_k
        var cell = List[Q]()  # s_k = sum_a |sigma_k(l_a)|
        for k in ks:
            var start = q_int(0)
            var side = q_int(0)
            for a in range(3):
                var u = roots.upper(k, lengths[a], BOUND_STEPS)
                start = require_q(start.add(u.mul(q_int(box[a]))), "start cylinder")
                side = require_q(side.add(u), "cell side")
            var fixed = largest(roots, k, digits).div(q_int(1).sub(roots.contraction(k)))
            cylinder.append(q_max(require_q(fixed, "contracting bound"), start))
            cell.append(side^)

        self.box = q_int(9)
        for m in range(3):
            var r = roots.upper(0, theta[m], BOUND_STEPS).mul(lmax)
            for idx in range(len(ks)):
                var term = roots.upper(ks[idx], theta[m], BOUND_STEPS).mul(cylinder[idx])
                r = r.add(term.mul(q_int(2 if pair else 1)))
            var side = q_floor_abs(require_q(r, "coordinate bound")).mul(q_int(2)).add(q_int(1))
            self.box = require_q(self.box.mul(side), "box count")

        var height = lmax.copy()  # l_max + s_0
        for a in range(3):
            height = require_q(height.add(roots.upper(0, lengths[a], BOUND_STEPS)), "cylinder height")
        var volume = require_q(height.mul(q_int(18)), "volume count")
        for idx in range(len(ks)):
            var side = cylinder[idx].add(cell[idx])
            # 2 (A + s) for a real conjugate; for a pair pi (A + s)^2, over half |det G|
            var area = side.square().mul(q_int(710)).div(q_int(113)) if pair else side.mul(q_int(2))
            volume = require_q(volume.mul(area), "volume count")
        var index = q_int(length_matrix(tables).det())
        var det_squared = q_abs(q_int(discriminant(tables.field))).mul(index.square())
        self.volume = q_floor_abs(require_q(volume.div(sqrt_lower(det_squared)), "volume bound"))

    def value(self) -> Q:
        return q_min(self.box, self.volume)


def sqrt_lower(x: Q) raises -> Q:
    """A positive rational `s` with `s^2 <= x`, within a factor `1 + 2^-BOUND_STEPS`
    of the root, for `x >= 1`."""
    if x.lt(q_int(1)):
        raise Error("box size bound: the trace form of integral lengths has |det| >= 1")
    var hi = q_int(2)
    while require_q(hi.square(), "square root doubling").le(x):
        hi = require_q(hi.mul(q_int(2)), "square root doubling")
    var lo = require_q(hi.div(q_int(2)), "square root half")
    for _ in range(BOUND_STEPS):
        var mid = midpoint(lo, hi)
        if require_q(mid.square(), "square root").le(x):
            lo = mid^
        else:
            hi = mid^
    return lo^


def require_within(v: VertexCoincidenceVerdict, bound: Q) raises:
    """Lemma 2, and Lemma 3 where its hypothesis `holds`; raises on a violation.
    A capped graph is not a closure, so it is not compared."""
    if v.capped:
        return
    if bound.lt(q_int(v.states)):
        raise Error("box size bound: a closed box graph exceeds N(sigma)")
    if v.holds and bound.le(q_int(v.deepest)):
        raise Error("box size bound: K_V exceeds N(sigma) - 1")


struct CheckedVerdict(Copyable, Movable):
    var verdict: VertexCoincidenceVerdict
    var bound: BoxSizeBound

    def __init__(out self, sigma: List[List[Int]]) raises:
        """`decide_vertex_coincidence`, refused unless it obeys the size bound."""
        var tables = build_seed_overlap_tables(sigma)
        self.verdict = decide_vertex_coincidence_from(tables)
        self.bound = BoxSizeBound(tables, start_box(tables, self.verdict.radii))
        require_within(self.verdict, self.bound.value())
