# Net-three descent and periodic exits at permanent two

November 29, 2026. Repository baseline `e44cf97994e7ff0b694b442c1187349be6aa19a7`.

## Source decision

The proposed result is a rank decrease from the long-gap \(Q_1(2,s)\)
chart with nine B-free ranks and eleven surplus B units. The separate
periodic-origin check asks for exact ordered exits from the `BC`/`CC`
leftmost cycle. Both checks use the original words and full integral
offsets.

- Minervino–Thuswaldner, Definition 9.4 and Propositions 9.5 and 9.8,
  relate geometric (F) to finite expansions and give a finite zero-expansion
  graph in the non-unit setting. The later-start selector is available on
  the (F) class. A legal interior periodic orbit requires a different exit.
  [Primary text](https://www.numdam.org/item/10.5802/aif.2884.pdf)
- Akiyama–Lee, §4 and Theorem 4.1, use actual substitution overlap edges and
  an exact finite graph criterion under their Meyer hypothesis. The
  occurrence comparison transfers to the present one-dimensional setting.
  The chamber still needs a uniform choice of marks and a counter bound.
  [Primary text](https://arxiv.org/pdf/1003.2898)
- Barge–Štimac–Williams, Theorem 3.2 and Corollary 2, use finite
  balanced-pair closure with equal-label coincidence. Their spectral
  conclusion needs that stronger terminal condition and complete carrier.
  Here a common left boundary can end a BH path with distinct labels.
  [Primary text](https://web.math.pmf.unizg.hr/~sonja/PDSfinal.pdf)

The repository's [periodic-pair argument](p1b-strict-zipper-periodic-pair-2026-10-02.md)
and [literal overlap relation](../proof/PscVerif/PscVerif/ZeroFibreOverlap.lean)
already supply the cut-to-occurrence interpretation. The short-centre problem
is the existence of a cut with a suitable rank. The companion chamber
review separates the nine-deficit net-two case from net three. The
original-index updates and independent replay are included below.

Proceed on the bounded surplus budget with an explicit mark-sensitive tie
case. Retain the nonzero leftmost cycle and a same-counter unmarked return as
negative controls. An equal-label spectral theorem or a universal BH
conclusion requires further coverage.

## Work shown

### Assumptions and hypotheses

Use the C-prefix gaps of the permanent-two companion substitution
\((B,C,W)\) with counts \((2,r+2,r)\) in \(W\). The \(L=r-1\) noninitial
ranks have nine weights \(-1\), eleven positive units, and two A marks.
Raw net is the sum of weights. An omission of width \(k\) is the union of
a prefix and suffix of total width \(k\). Its complement is one gap between
two actual C marks. This is the convention in `SIX-HIGH.md` and
`NINE-UPPER.md` of the chamber review.

The incidence acts by \(M(x,y,z)=(2z,x+(r+2)z,y+rz)\). Its
characteristic polynomial is \(X^3-rX^2-(r+2)X-2\). The signs
at \(r+1\) and \(r+2\) are minus and plus, giving a root
\(\beta\in(r+1,r+2)\). The signs at \(-1,-1/2,0\) give the
other roots in \((-1,-1/2)\) and \((-1/2,0)\) for \(r\ge5\).
The incidence graph has the three-cycle \(A\to B\to C\to A\) and a
self-loop at C, so the incidence is primitive. The positive eigenrow
\((1,\beta,\beta^2)\) identifies \(\beta\) as the Perron root. The monic
cubic has no rational root because its contracting roots are nonintegral
and the expanding root exceeds two, leaving none of the possible roots
\(\pm1,\pm2\).

Start at \(Q_1(2,s)\), with \(s\ge12\). Put \(u=s-2\), \(j=s-1\) and
\(g=s+1\). Assume that \(L=2u+C\), \(C>0\), and the smaller net among
the two width-\(j\) end omissions is three. Let \(D\) be the net of the
centre of length \(C\).

### Derivation / reduction

For omitted net \(e\) and omitted A count \(a'\), a width-\(j\) omission
gives \(T_1(2+a',s-1+e)\). A width-\(u\) omission gives
\(Q_1(2+a',s-2+e)\). Thus \(e\le1\) in either move lowers rank, and
\(e=2,\ a'>0\) in the second move lowers rank at the same counter.
The rank is \(10s+5f+4-a\), where \(f=0\) on \(T\), \(f=1\)
on \(Q\), and \(a\) is the current excess coefficient.
Assume the direct descents are unavailable. Every width-\(j\) omission
has net at least two, as does every width-\(u\) omission. A width-\(u\)
omission of net two contains no A. In particular \(D\le-2\).
The marked moves of `SIX-HIGH.md` use the negative difference of the
C prefixes bounding a gap. With \(x=2+a\), the chart shifts in order
\(T_1,Q_1\) are \((x,r+1+t,-1)\) and \((-x,-(r+1+t),2)\) at
counter \(t\). A length-\(k\) gap of net \(w\) and A count \(p\)
subtracts \((p,k+w,k)\) after inflation. Exchange the tracks for a
move that stays in the same chart. This gives the counter and
excess changes at the two original occurrences.

Put \(\gamma=(\beta+1)^{-1}\), so \(\beta^2=(r+1)\beta+1+\gamma\).
The two physical displacements are \(t\beta+x-1-\gamma\) and
\((r+1-t)\beta+2(1+\gamma)-x\). Both lie strictly between zero
and \(\beta^2\) for \(0\le t\le r\) and \(2\le x\le4\), using
\(\beta>r+1\) and \(0<\gamma<1\) at the endpoints. Thus each allowed
counter change preserves strict overlap at the selected C marks.

An omission of width \(j\) and net two gives \(T\) at \(s+1\).
A length-\(s\) gap of net \(w\le0\), or net one with an A, then gives a
lower \(Q\) rank. The new counter is \(s-1-a'+w\). An omission of
width \(j\) and net three gives \(T\) at \(s+2\). A length-\(g\) gap
of negative net lowers the counter. A zero-net gap also suffices if
either the gap contains an A or \(a'>0\), since the new counter is
\(s-a'+w\). All these counters are nonnegative since \(w\ge-9\) and
\(a'\le2\). The assumed geometry gives \(s+2\le r\).

#### Net-two fallback for any width-\(j\) omission

This fallback uses any width-\(j\) omission of net two, including one
that uses both ends. Here \(C\le s\), and the remaining centres are
handled below. Suppose the desired length-\(s\) gap is unavailable.
If \(C=s\), the centre itself has negative net. Otherwise put
\(v=s-C\), \(m=C-2\), so \(v+m=u\). Split each width-\(u\) end into
an outer part of length \(m\) and an inward part of length \(v\).
Here \(m>0\). For \(D=-3\) the lighter end has net two, and its
width-\(j\) extension forces a positive adjacent central rank. For
\(D=-2\) both end nets are two, both adjacent central ranks are
positive, and both As lie in the centre. The other possibilities
have \(C\ge-D\ge4\).

Extending the centre by either inward part must give net at least one,
and at least two if it meets an A. Thus the two inward nets are each at
least four for \(D=-2,-3\), at least five for \(D=-4\), and \(D\le-5\)
would exceed the eleven-unit budget. At \(D=-2,-4\) the outer sum is at
most \(-4\), the lighter outer part has net at most \(-2\), and at most
one surplus unit is outer. If \(j\le2m\), omit the full lighter outer
part and part of the other. Otherwise omit both outer parts and
\(j-2m\le v\) ranks from the inward part with fewer surplus units.
Its surplus is at most five. Either omission has net at most one.

At \(D=-3\), the outer sum is at most \(-3\), the lighter outer
net is at most \(-2\), and there are at most two outer surplus units.
The same choices work when \(j\le2m\) or the outer sum is at most
\(-4\). In the remaining case the inward nets are both four.
Both centre extensions have net one, so both As are outer. Shorten
the two omissions that use both outer parts by one inward rank.
They now have width \(u\) and both contain both As. Avoiding a
\(Q\) descent forces each of the shortened inward pieces to have
net at least six, since the outer sum is \(-3\). Their combined
surplus would exceed eleven.

#### Short-centre net three

We can now assume every width-\(j\) omission has net at least three.
If a length-\(g\) gap has negative net, or zero net and an A, use any
available net-three entry. Otherwise split each end at \(v=g-C\),
\(m=C-3\), with \(v+m=u\). Here \(v,m>0\) by the same centre bounds
as above. Denote the inward nets by \(I_0,I_1\), the outer nets by
\(O_0,O_1\), and their sum by \(O\). The length-\(g\) centre extensions
force \(I_i\ge-D\), strengthened by one when the extension contains
an A. When \(j>2m\), set \(k=j-2m=v-m+1\). The two width-\(j\)
omissions made from both outer parts and the outermost \(k\) ranks
of one inward part each have net at least three.

- **\(D\le-5\).** Only \(D=-5\) fits. Both inward nets are at least five.
  There is at most one surplus unit outside them, \(O\le-3\), and the
  lighter outer net is at most \(-2\). Omitting from the outer parts
  alone when \(j\le2m\), or including the inward side with at most five
  surplus units when \(j>2m\), gives net at most two.
- **\(D=-2\).** Both As are central, and the two positive central
  endpoints use at least two units. Thus \(I_i\ge3\),
  \(O_i\le-1\) and \(O\le-2\). At most three surplus units are outer,
  and the lighter inward surplus is at most four. The same omissions
  give net at most two.
- **\(D=-4\).** Each \(I_i\ge4\), \(O\le-2\), and at most three
  surplus units are outer. If \(j\le2m\), a whole lighter outer part
  has net at most \(-1\), so the omitted net is at most two. If
  \(j>2m\) and \(O\le-3\), use the inward side with at most five
  surplus units. The remaining case has \(I_0=I_1=4,\ O=-2\).
  The zero-net extensions keep both As in the outer parts. Shortening
  each \(j\) omission to width \(u\) preserves both As, so the
  retained inward pieces must each have net at least five.
  The two remaining tails of length \(m\) therefore have net at most
  \(-1\) each and contain at most one surplus unit in total. Extend
  the centre inside those tails when \(v\le2m\). If \(v>2m\), include
  both tails and extend on the side with fewer surplus units in its
  shortened piece, at most five. The resulting gap net is negative
  in either case.

For **\(D=-3\)** the end nets are two and three. Orient the lighter end
on side zero. Then \(O_0\le-1,\ O_1\le0\), and there are at most four
outer surplus units. If \(j\le2m\), the two omissions formed by
taking one whole outer part and a portion of the other would need
at least four surplus units on one side and three on the other
to both have net at least three. This exceeds four.

If \(j>2m\), the two width-\(j\) omissions would each need inward
net at least \(3-O\). The positive central endpoint leaves at most
ten units for both, so \(O\) is either \(-2\) or \(-1\).

- **\(O=-2\).** The selected inward pieces of length \(k\) each
  require net five, consuming ten surplus units. The two remaining
  inward tails of length \(m-1\) are nonpositive and their sum is
  \(-3\). If \(v\le2(m-1)\), extend inside the tails. Otherwise take
  both tails and add at most five units from one inward piece.
  The resulting net is at most \(-1\).
- **\(O=-1\).** Both inward nets are three, and the zero-net centre
  extensions leave both As in the outer parts. Shorten both width-\(j\)
  omissions to width \(u\) while keeping both outer parts. Their
  inward pieces must have net at least four. The two remaining
  tails of length \(m\) have net at most \(-1\) each and at most two
  surplus units combined. For \(v\le2m\), extend inside those tails.
  Otherwise include both tails and use the side with smaller surplus
  in its shortened piece, at most five. This gives a gap of net at
  most zero. Equality forces both tail nets to be \(-1\) and both
  shortened pieces to have five surplus units and net four. No
  positive units remain after counting the positive central endpoint.
  Restoring the first rank of either tail therefore gives a width-\(j\)
  omission of net at most three and hence exactly three. It omits
  both As. Use this entry, so \(a'=2\). The zero gap now returns to
  \(Q\) at counter \(s-2\).

This supplies a rank decrease for the short-centre net-three cell,
with all windows interpreted as the actual C-prefix cuts. The
fallback is needed because a width-\(j\) omission of net two need
not itself lower the rank.

#### Long-centre net two and net three

Suppose the centre has length \(C\ge g\). The same argument below
covers the width-\(s\) return if a net-two entry is available. For a
forward window width \(G\), divide \(C=qG+t\), \(0\le t<G\).
An exact partition with \(t=0\) immediately has a negative window
because \(D<0\). Otherwise there are \(q\) covers by \(q+1\) windows.
The cover indexed by \(i\) uses \(i\) ordinary \(G\)-blocks from the
left and then \(q+1-i\) blocks shifted by \(t\). Its sole repeated
overlap is \([(i-1)G+t,iG)\), in centre coordinates. These
\(q\) possible repeated overlaps are disjoint and omit the two
centre endpoints. A cover counts net \(D\) plus its overlap net.
In particular its counted net is at most \(2D+9\), since the
centre carries at most \(D+9\) surplus units.

For a net-two entry, take \(G=s\). If no forward gap lowers rank
then every window has net at least one, and net at least two
when it contains an A. This rules out \(D\le-4\) by the cover
bound. At \(D=-3\) the lighter end has net two and an adjacent
positive central endpoint. At \(D=-2\) both central endpoints
are positive and both As are central. In either case only five
surplus units can be in the repeated overlaps. Each overlap needs
net at least \(q+4\), counting at least one extra unit from the
central marks when \(D=-2\). Thus \(q=1\) and the sole overlap
has net five. All nine deficits are central. The two tails of
length \(t\) sum to net \(-8\) for \(D=-3\) or \(-7\) for \(D=-2\).
A tail of net at most \(-4\) can be extended outward to width \(s\)
through a nonnegative end of net at most three. This gives a
negative return. The required extension fits since \(t\ge4\).

For net three take \(G=g\). It suffices to find a negative window
or a zero window with an A, or to reduce to a net-two or direct
omission. Assume every width-\(g\) window is nonnegative and
every such window containing an A is positive. The cover bound
rules out \(D\le-5\). In each remaining case only one repeated
overlap is possible, so there are two tails of common width
\(t\). Extending one tail outward to width \(g\) uses exactly
\(g-t\) adjacent ranks of its end. The tail nets below always
give \(t\ge3\), so \(g-t\le u\).

- **\(D=-4\).** The centre has at most five surplus units and
  each repeated overlap needs net at least four. If the overlap
  has net five, all nine deficits are central. Some tail has net
  at most \(-5\), and each nonnegative end has net at most four.
  If the overlap has net four, the tails both have net \(-4\).
  When all deficits are central, use the lighter end, of net at
  most three. Otherwise the centre uses exactly four surplus
  units, all in the overlap, and has eight deficits. Neither
  central endpoint is positive, so the two width-\(u\) end nets
  are three each by the width-\(j\) end condition. At least one
  end has no deficit. In all cases an outward extension is
  negative.
- **\(D=-3\).** The lighter end has net two and contributes a
  positive central endpoint. At most five surplus units remain
  available to the repeated overlaps, each of net at least
  three. At overlap net five all deficits are central, and a tail
  of net at most \(-4\) can extend through an end of net at most
  three. At overlap net four the tails have nets \(-4,-3\)
  and at most one deficit is external. If the \(-4\) tail
  extends into the lighter end or an end with no deficit, the
  result is negative. Otherwise the lighter end is clean and
  gives a negative extension from the \(-3\) tail. At overlap
  net three both tails have net \(-3\), and there are at least
  four central surplus units. If neither outward extension is
  negative then each length-\((g-t)\) piece added from an end
  has net at least three. Thus \(m=t-3>0\), since the lighter
  full end has net two. The outer parts of length \(m\)
  therefore have total net at most \(-1\), with the lighter of
  net at most \(-1\). At most one surplus unit is in the outer
  parts and the smaller surplus in the two added pieces is at
  most three. If \(j\le2m\), omit a full lighter outer part and
  part of the other. If \(j>2m\), omit both outer parts and
  \(j-2m\le g-t\) ranks from the added piece with fewer surplus
  units. The omitted net is at most two.
- **\(D=-2\).** The central endpoints are positive and the
  centre contains both As. The overlaps each need net at least
  three, with at most five surplus units available to them.
  With overlap net five all deficits are central and an outward
  shift of the more negative tail is negative. At overlap net
  four the tail net sum is \(-6\), with at most one external
  deficit. A tail of net at most \(-4\) extends negatively.
  If both are \(-3\), extend toward the clean end of net two.
  Finally at overlap net three the two windows have nets zero
  and one. They cannot share an A in their overlap, and the
  zero window contains no A. Both As are therefore in the
  tail of net \(-2\), with the other tail of net \(-3\).
  To avoid a negative or marked zero extension, both added
  pieces must have net at least three. Each end has total net
  two, so each end must have an external deficit. There can be
  only two such deficits, since the overlap and the two centre
  endpoints use at least five surplus units. Each end therefore
  has exactly three surplus units, all in its added piece.
  The two outer parts have net \(-1\) each and no surplus.
  In particular they have positive length, and the same two
  ways of making a width-\(j\) omission give net at most one.

This closes the long-gap least-coefficient net-three cell for
\(s\ge12\) at both centre lengths. A width-\(j\) omission of net two
can occur at an interior split between the two ends, so the fallback
must accept any such split.

#### Labelled exits from both periodic origin phases

For each \(d\ge2\) and \(n\ge0\), put \(r=d+n+3\) and use
\[
W=BC\,B^{d+3}AC\,BAC\,(BC)^n C^d,\qquad \sigma=(B,C,W).
\]
This has \(d\) B-free ranks, with exactly \(d+2\) surplus B units
in the noninitial rank containing the first A. The initial \(BC\)
and the penultimate C give periodic interior positions
\(v_0=(-2,-r,1)\) and \(v_1=(2,r-1,0)\). With the positive lengths
\(\ell=(1,\beta,\beta^2)\), the two positions are interior.
The equation \((M+I)v_0=e_C\) gives \(\ell(v_0)=\beta^2/(\beta+1)\),
and \(\ell(v_1)=\beta^2-\ell(v_0)-\beta>0\). The first C and penultimate
C send one position to the other. The two tests at the prescribed C
phase of the anchor ray are the \(C,C\) packets with offsets \(-v_0\)
and \(-v_1\). Each becomes a \(B,C\) packet at the other offset when
the anchor takes the first B. Taking the sole child of B and the
original C mark for the return gives the C-anchor packet again.

A run B at pair index \(j\) has prefix \((2,d+5+j,3+j)\). The
following C has prefix \((2,d+6+j,3+j)\). From a \(B,C\) packet
with shift \((0,h,-1)\), take the sole child on the B track and
the run B at \(j=r-h-2\) on the C track. The new packet is
\(C,B\) with shift \((0,d+1-h,1)\). The swapped move is available
in the other orientation. When \(h\) is a positive multiple of
\(d+1\) and \(h\ge2(d+1)\), these are literal run marks and lower
the counter by \(d+1\). At \(h=d+1\), the final run C supplies
prefix \((2,r+2,r-d-1)\), giving \(C,C\) at offset zero.

For the first phase and \(n\ge d+3\), choose \(j,q\) with
\(n-2=j+(d+1)q\), \(0\le j\le d\), \(q\ge1\).
Use the first C against the initial B at index \(j+4\).
This gives \(C,B\) with shift \((-2,-d-(d+1)q-3,1)\).
Take the run B at pair index \(j\) against the sole short
child, obtaining \(B,C\) with shift \((0,(d+1)q,-1)\).
For the second phase and \(n\ge d+4\), choose the remainder
from \(n-3=j+(d+1)q\). Take the initial B at index \(j+4\)
against the last C. The new shift is \((2,d+(d+1)q+3,-1)\)
on \(B,C\). Take the sole short child against the run B
at pair index \(j+1\), obtaining the swapped counter packet.
Either route then takes \(q\) further steps.

For \(2\le n\le d+2\) the first phase instead takes the first
C against the initial B at index \(n+2\) and then the C
mark of prefix \((2,r,n)\) against the sole short child.
For \(2\le n\le d+3\) the second phase takes the initial B
at index \(n+1\) against the last C, then the sole short
child against that same C mark. This mark is the C after
the second A at \(n=2\), and the C of run pair \(n-3\)
otherwise. The two small cases use the following zero-based
original indices, top first.

| Case | First relative phase | Second relative phase |
| --- | --- | --- |
| \(n=0\) | \((2,d+6),(0,1)\) | \((1,2r+2),(1,d+6),(2,3),(0,0)\) |
| \(n=1\) | \((1,d+6),(2r+3,1)\) | \((1,2r+2),(0,d+6),(0,1)\) |

Lean proves the literal prefix splits, incidence updates, modular
entry, and counter induction in `BHCompanionPeriodicExit.lean`.
Strictness propagates backwards from the final common positive
tile, by containment of the chosen children in the inflated
parents. This uses `overlap_reach_of_literal_path`, so the proof
covers the original ordered overlap relation throughout, including
the edges where the roles of the tracks change.

### Evidence and replay

The Lean modules are registered with the proof bank. Build the local
endpoints on the checked-in toolchain with

```sh
cd proof/PscVerif
lake --no-cache build PscVerif.ZeroFibreOverlap PscVerif.BHCompanionPeriodicExit PscVerif.BHCompanionNetThree
```

The common-start equivalence in `ZeroFibreOverlap.lean` applies to
unequal child labels as well. The periodic-exit endpoints check the
existence of positive lengths, original prefix identities, internal
descent and strictness at the level of the literal overlap relation.
`BHCompanionNetThree.lean` checks the integer rank changes, the surplus
bounds and the equality that restores the marked net-three omission.
The proofs that choose contiguous intervals and assemble the
nine-deficit rank descent are the written argument above. The axiom
audit of the strict-path, scaling-length and selected chart endpoints
reports only `propext`, `Classical.choice` and `Quot.sound`.

The independent exact replay uses the repository's cubic sign oracle
and original-index cut updates. For each \(d=2,\ldots,20\)
it used \(n\in\{0,1,2,d,d+2,d+3,d+4,d+5,2d+7,3d+9\}\), with
duplicate pairs removed. It also used \((d,n)=(9,107),(9,188),(9,229),
(31,87),(64,140),(128,263)\). All 390 paths on 195 substitutions
reached the labelled zero. The replay checked 1,238 strict edges,
with longest path length 24. A separate replay of the two leftmost
cycle edges in each relative phase checked 780 strict edges.

Run this command from the repository root. It uses the existing
independent cubic sign checker on both the parent and child of every
original-index cut. It enumerates exactly the specified transcripts.

```sh
python3 -E - <<'PY'
from reference.psc_research.overlap_graph import Field, charpoly

BASIS = ((1, 0, 0), (0, 1, 0), (0, 0, 1))

class Replay:
    def __init__(self, word):
        self.images = {1: (2,), 2: (3,), 3: word}
        self.field = Field(*charpoly(self.images))

    def interior(self, packet):
        top, bottom, shift = packet
        field = self.field
        return (field.sign(field.add(shift, BASIS[bottom - 1])) > 0
                and field.sign(field.sub(shift, BASIS[top - 1])) < 0)

    def cut(self, packet, i, j):
        assert self.interior(packet), ("non-strict parent", packet)
        top, bottom, shift = packet
        top_word, bottom_word = self.images[top], self.images[bottom]
        assert 0 <= i < len(top_word) and 0 <= j < len(bottom_word)
        top_prefix = tuple(top_word[:i].count(a) for a in (1, 2, 3))
        bottom_prefix = tuple(bottom_word[:j].count(a) for a in (1, 2, 3))
        field = self.field
        offset = field.add(field.mul(field.beta, shift), field.sub(bottom_prefix, top_prefix))
        child = (top_word[i], bottom_word[j], offset)
        if not self.interior(child):
            raise ValueError(("non-strict child", child))
        return child

def cut_sequence(d, n, phase):
    r = d + n + 3
    if n == 0:
        return ([(2, d + 6), (0, 1)] if phase == 0 else
                [(1, 2*r + 2), (1, d + 6), (2, 3), (0, 0)])
    if n == 1:
        return ([(1, d + 6), (2*r + 3, 1)] if phase == 0 else
                [(1, 2*r + 2), (0, d + 6), (0, 1)])
    run = d + 10
    if n <= d + 2 + phase:
        direct = d + 9 if n == 2 else run + 2*(n - 3) + 1
        return ([(1, n + 2), (direct, 0)] if phase == 0 else
                [(n + 1, 2*r + 3), (0, direct)])
    q, j = divmod(n - 2 - phase, d + 1)
    cuts = ([(1, j + 4), (run + 2*j, 0)] if phase == 0 else
            [(j + 4, 2*r + 3), (0, run + 2*(j + 1))])
    top_short = phase == 0
    for count in range(q, 0, -1):
        index = (run + 2*(r - (d + 1)*count - 2) if count > 1 else
                 run + 2*n - 1)
        cuts.append((0, index) if top_short else (index, 0))
        top_short = not top_short
    return cuts

cases = {(d, n) for d in range(2, 21)
         for n in (0, 1, 2, d, d + 2, d + 3, d + 4, d + 5, 2*d + 7, 3*d + 9)}
cases.update(((9, 107), (9, 188), (9, 229), (31, 87), (64, 140), (128, 263)))
lengths = []
cycle_edges = 0
for d, n in sorted(cases):
    word = (2, 3) + (2,)*(d + 3) + (1, 3, 2, 1, 3) + (2, 3)*n + (3,)*d
    replay = Replay(word)
    r = d + n + 3
    offsets = ((2, r, -1), (-2, 1-r, 0))
    marks = (1, len(word) - 2)
    for phase, offset in enumerate(offsets):
        root = (3, 3, offset)
        cycle = replay.cut(root, 0, marks[phase])
        assert cycle == (2, 3, offsets[1 - phase])
        assert replay.cut(cycle, 0, marks[1 - phase]) == root
        cycle_edges += 2

        packet = root
        cuts = cut_sequence(d, n, phase)
        for i, j in cuts:
            packet = replay.cut(packet, i, j)
        assert packet == (3, 3, (0, 0, 0))
        lengths.append(len(cuts))

    if (d, n) == (9, 2):
        touching = replay.cut((3, 3, offsets[0]), 1, 4)
        try:
            replay.cut(touching, 19, 0)
        except ValueError as error:
            assert error.args == (("non-strict child", (2, 3, (0, 0, -1))),)
        else:
            raise AssertionError("accepted a touching child")

assert (len(cases), len(lengths), sum(lengths), max(lengths), cycle_edges) == (
    195, 390, 1238, 24, 780)

for v in (8, 9, 55, 56, 80):
    retained = [-1] + [0]*(v - 5) + [5]
    tail = [0, 0, -1]
    weights = ([-1, 0, 0] + retained + tail + [1, -1, -1, -1, -1, 0]
               + tail[::-1] + retained[::-1] + [0, 0, 0])
    r, s = len(weights) + 1, v + 5
    rows = [(2, 3)]
    for rank, weight in enumerate(weights, 1):
        a = (1,) if rank in (r - 2, r - 1) else ()
        rows.append(a + (2,)*(1 + weight) + (3,))
    word = tuple(letter for row in rows for letter in row)
    replay = Replay(word)
    marks = [index for index, letter in enumerate(word) if letter == 3]
    root = (3, 3, (-2, -(r + 1 + s), 2))
    for start, omitted_as, counter in ((v + 1, 2, s - 2), (s - 1, 0, s)):
        entry = replay.cut(root, marks[start + r - s], marks[start])
        assert entry == (3, 3, (2 + omitted_as, r + 1 + s + 2, -1))
        exit_packet = replay.cut(entry, marks[v + s + 1], marks[v])
        assert exit_packet == (3, 3, (-2, -(r + 1 + counter), 2))
print("195 substitutions, 390 exits, 1238 exit edges, 780 cycle edges, five marked ties")
PY
```

### Negative controls

The two interior origin positions returned to one another in every
replay of the one-track rule. At \(r=14,d=9\), changing the second
top mark from C at index 18 to B at index 19 produces
\((B,C,(0,0,-1))\), a touching pair that the strict check rejected.

To test the marked rank tie on actual C cuts, take \(C=6,m=3\) and
\(v\in\{8,9,55,56,80\}\), with \(u=v+m\) and \(s=u+2\).
The weights occur in the following order.

- the left outer weights \((-1,0,0)\)
- \(R=(-1,0^{v-m-2},5)\) followed by \(K=(0,0,-1)\)
- the centre \((1,-1,-1,-1,-1,0)\)
- the reversals of \(K\) and \(R\), followed by outer weights \((0,0,0)\)

Put the two A marks at the last two ranks. Use the width-\(j\) omission
with prefix length \(v+1\), and the length-\(g\) forward gap starting
after rank \(v\). The marked omission returns at \(s-2\). The same
gap after the net-three prefix omission of width \(j\), with both As
retained, returns at \(s\). Both two-edge transcripts replayed for all
five fixtures. These controls compare those two routes directly.

### Non-claims / remaining gaps

The periodic result quantifies over this word family and the two
specified relative origin phases at both anchor letters. Other periodic
origin cycles and placements of the deficits or surplus B units require
coverage. The chart result is the long-gap net-three case at \(Q_1(2,s)\)
for \(s\ge12\). The remaining nine-deficit chart cases, finite traces and
end-to-end Lean composition remain open. General permanent-two BH and
universal ternary BH retain their recorded scopes.
