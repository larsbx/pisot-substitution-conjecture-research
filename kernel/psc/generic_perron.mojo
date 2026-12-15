"""Dimension-independent Q[X]/(f) adapter over the pinned exact kernels.
A quotient is a field under irreducibility; do not infer irreducibility from
an isolated real root. Inverse is accepted only with an exact Bezout check.
All polynomial coordinates are low degree first, normalized by qpoly.
"""
from finite_exact.rat_q import Q
from finite_exact.closed_interval import IQ
from finite_linear_algebra import qpoly
from finite_linear_algebra.scalar import q_int
from psc.exact import q_sign, midpoint, strict_sign


def checked_poly(p: List[Q]) raises:
    for a in p:
        if a.rejected:
            raise Error("rejected polynomial coefficient")


def poly_equal(a: List[Q], b: List[Q]) -> Bool:
    for x in a:
        if x.rejected:
            return False
    for x in b:
        if x.rejected:
            return False
    var aa = qpoly.normalize(a)
    var bb = qpoly.normalize(b)
    if len(aa) != len(bb):
        return False
    for i in range(len(aa)):
        if not aa[i].eq(bb[i]):
            return False
    return True


struct PerronQuotient(Copyable, Movable):
    var modulus: List[Q]
    var lo: Q
    var hi: Q

    def __init__(out self, modulus: List[Q], lo: Q, hi: Q):
        self.modulus = modulus.copy()
        self.lo = lo.copy()
        self.hi = hi.copy()

    @staticmethod
    def checked(modulus: List[Q], lo: Q, hi: Q, steps: Int = 32) raises -> PerronQuotient:
        checked_poly(modulus)
        if len(modulus) < 2 or not modulus[len(modulus)-1].eq(Q.one()):
            raise Error("nonconstant monic modulus required")
        if lo.rejected or hi.rejected or not Q.one().le(lo) or not lo.lt(hi) or steps < 0:
            raise Error("invalid expanding root bracket")
        # A strict sign change and exactly one distinct real root in interval.
        var chain = qpoly.sturm_chain(modulus)
        var l = lo.copy()
        var h = hi.copy()
        var s = q_sign(qpoly.evaluate(modulus, l))
        if s == 0 or q_sign(qpoly.evaluate(modulus, h)) != -s or qpoly.variation_difference(chain,l,h) != 1:
            raise Error("root bracket does not isolate a sign-changing root")
        for _ in range(steps):
            var m = midpoint(l,h)
            var sm = q_sign(qpoly.evaluate(modulus,m))
            if sm == 0:
                if not Q.one().lt(m):
                    raise Error("nonexpanding root")
                return PerronQuotient(modulus,m,m)
            if sm == s:
                l = m.copy()
            else:
                h = m.copy()
        if not Q.one().lt(l):
            raise Error("expansion unresolved")
        return PerronQuotient(modulus,l,h)

    def reduce(self, p: List[Q]) raises -> List[Q]:
        checked_poly(p)
        if len(p) < len(self.modulus):
            return qpoly.normalize(p)
        return qpoly.remainder(p,self.modulus)

    def add(self, a: List[Q], b: List[Q]) raises -> List[Q]:
        checked_poly(a)
        checked_poly(b)
        return self.reduce(qpoly.add(a,b))

    def sub(self, a: List[Q], b: List[Q]) raises -> List[Q]:
        checked_poly(a)
        checked_poly(b)
        return self.reduce(qpoly.sub(a,b))

    def mul(self, a: List[Q], b: List[Q]) raises -> List[Q]:
        checked_poly(a)
        checked_poly(b)
        return self.reduce(qpoly.mul(a,b))

    def scale(self, a: List[Q], n: Int) raises -> List[Q]:
        checked_poly(a)
        return self.reduce(qpoly.scale(a,q_int(n)))

    def beta(self, a: List[Q]) raises -> List[Q]:
        checked_poly(a)
        var shifted = List[Q]([Q.zero()])
        for x in a:
            shifted.append(x.copy())
        return self.reduce(shifted)

    def inverse(self, a: List[Q]) raises -> List[Q]:
        var r = self.modulus.copy()
        var s = self.reduce(a)
        var u = List[Q]()
        var v = List[Q]([Q.one()])
        while len(s) != 0:
            var step = qpoly.divide(r,s)
            if step.rejected:
                raise Error("Euclidean division refused")
            var nv = qpoly.sub(u,qpoly.mul(step.quotient,v))
            r = s^
            s = step.remainder.copy()
            u = v^
            v = nv^
        if len(r) != 1:
            raise Error("not a unit in polynomial quotient")
        var out = self.reduce(qpoly.scale(u,Q.one().div(r[0])))
        if not poly_equal(self.mul(a,out),[Q.one()]):
            raise Error("inverse identity failed")
        return out^

    def sign(self, a: List[Q]) raises -> Int:
        var p = self.reduce(a)
        if len(p) == 0:
            return 0
        var box = IQ(self.lo,self.hi)
        var acc = IQ.singleton(Q.zero())
        for k in range(len(p)-1,-1,-1):
            acc = acc.mul(box).add(IQ.singleton(p[k]))
        var z = strict_sign(acc)
        if z == 0:
            # An exact singleton can certify equality. Otherwise unresolved
            # is not equality (including reducible moduli and near-zero values).
            if acc.is_singleton() and acc.lo.eq(Q.zero()):
                return 0
            raise Error("algebraic sign unresolved: refine root bracket")
        return z
