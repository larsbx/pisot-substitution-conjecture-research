# H4: exact path-aligned partition comparison (continuation candidate)

**Status: complete end-to-end formal H4 source, locally kernel-checked at the pinned toolchain; hosted acceptance and governed registration remain separate.**
Base: merged #695, `cc7d866fbff547b2275e598a8a989c65c7191a2d`.
The predecessor passed hosted run 47577714733 (both the fresh pinned Lean
116 H4 + 30 collar-path receipts and Mojo-first H1/AP controls). None of
the predecessor's archived Lean files, receipts or governed proof inventory
is changed. This continuation is outside the governed proof bank.

## Work shown

### Assumptions and hypotheses

Retain the finite graph presentation with exact endpoint gluing and the
actual ordinary hull collar, positive lengths, expansion, common placed
primitivity level, and positive collar with `2 β ε < ℓ(a)`. The new
finite partition comparison applies to **any** finite indexed open cover
and any rational nerve cocycle; no irreducibility, recognition, graph
dimension or cohomology equality is assumed. The final H4 consumer explicitly retains bijective inflation. No change to recognizability,
Twins, eventual range, C4, R(4), or PSC hypotheses.

### Derivation / reduction

**1. Eliminate common nonuniform graph-cover construction.** Given two
strict finite partitions of the same real interval with times
`t₀<⋯<tₘ` and `u₀<⋯<uₙ`, equal starting and ending times and
equal endpoint target labels, write their labels as `aᵢ,bⱼ`.
For each open interval, require the actual geometric trace to lie in both
of its assigned endpoint target stars. If the two intervals overlap
strictly, any interior point of their intersection lies in all four
corresponding stars. The nerve cocycle identity at this point gives

    c(aᵢ,aᵢ₊₁) − c(bⱼ,bⱼ₊₁)
      = c(bⱼ₊₁,aᵢ₊₁) − c(bⱼ,aᵢ).

Define Aᵢ and Bⱼ as the respective sums of the first i and j steps.
For each overlapping pair of intervals the stronger prefix invariant is

    Aᵢ − Bⱼ = c(bⱼ,aᵢ).

Induct on i+j. If tᵢ<uⱼ, then j>0 and the predecessor interval
j−1 overlaps interval i. Apply the single triangle equation at an
interior point of that predecessor overlap and subtract its b-step.
The case uⱼ<tᵢ is symmetric and adds the a-step. If tᵢ=uⱼ and both
indices are positive, use the previous two overlapping intervals and
the displayed four-way equation. At start both labels agree and the
diagonal cocycle vanishes. At the last intervals, equal finishing times
ensure they overlap; the four-way equation and equal endpoint labels
give Aₘ=Bₙ. No sorted union or graph quotient of the nonuniform
partition enters this argument. This is equality of cochain sums, not
just their classes.

`H4PartitionNaturality.lean` proves this induction directly as
`overlap_prefix`, `partition_walk_sum_eq` and `trace_partition_sums`.
It also instantiates the source uniform partition: the interval between
k/(mesh+1) and (k+1)/(mesh+1) belongs to both source stars (strict
distance from both nodes less than one), so any existing `Over`
refinement maps its trace into both assigned target stars.
`uniform_to_aligned` compares that assignment with a path-aligned
partition on the same actual trace. The endpoint uniqueness lemmas use
the already proved near_zero/near_one; no boundary-only overlap is used.

**2. Preserve literal word order.** `H4LiteralWord.lean` produces the
alternating ordered sequence of each child tile and the flap of each
consecutive pair in the original word, with each occurrence repeated
when appropriate. It proves the flap legality implication and the sum
formula for `bdMap₁`; an input flap contributes exactly
last(image(left))/first(image(right)). The target mesh has three
oriented subedges per literal edge, in left-to-right order.
`H4AlignedBinding.lean` proves the exact flattened ordered subedge
list and proves its evaluation on an arbitrary target cocycle is
`bdMap₁` of the original edge integrals. Only diagonal pauses may be
erased; reversing or permuting a nonconstant traversal is not licensed.

**3. Assemble the existing interface.** `AlignedEdge` is independent
of the cochain being integrated. Its fields are strictly ordered
breakpoint times, endpoint labels, membership on every open
subinterval of the actual compressed inflation trace, and equality of
the **ordered list** of nonconstant target transitions with the literal
image's mesh-2 subedges. `bindingOfAligned` constructs the existing `GeometryPathBinding` from these
witnesses. It does not take a sum equality, cohomology equality, or H4 as
a premise; the remaining geometric witnesses are constructed below.

**4. Exact witness construction in Lean.** Let d=βε and
let p be the cumulative placed start of a child tile of length l.
For the tile input a, its physical coordinate ranges from d to
βℓ(a)−d. On each literal child, include p+d, p+l−d and their two affine
thirds; for each interior cut q include q−ε, q+ε and their two affine
thirds. Restrict these marked points to the physical input interval,
include its endpoints, remove duplicate times, and sort strictly.
Between a tile's compressed right tip and the next flap's beginning
(or a flap's end and the next compressed left tip) the actual
compressed trace is constant at the corresponding original vertex.
Convert physical x back to source parameter by
(x−d)/(βℓ(a)−2d). For the input flap, use the actual cut of the
last/first child and physical domain [−d,d]; include −ε,+ε and
their thirds, plus ±d; convert by (x+d)/(2d). This has one oriented
flap block and endpoint pauses. All active intervals are strictly
positive by `2d<ℓ` and (ε>0). Since `ε<d`, the indicated pauses
and active blocks are ordered without overlap. A uniform source
refinement at sufficiently fine mesh exists by
`compressedBond_mesh_refines`; no rationality of the actual lengths
is required.

The source binding is now implemented in `H4LocalTrace.lean`: from actual
placed child membership, the existing open-collar core/seam patch lemmas
identify the quotient point and the compression equations identify its
normalized coordinate. Source flap children are derived by literal last/first
placement, with the exterior intervals certified constant.
`H4FlapAlignment.alignedFlap` gives the five strictly ordered intervals and
their exact ordered transitions. `H4PartitionAssembly` proves that finite
chains concatenate across an identical endpoint without adding transitions.
`H4TileAlignment.wordCert` recursively concatenates full three-subedge child
cores and five-interval internal seams (two pauses, three subedges), restricting
actual placed membership and legal-pair membership to each suffix. The chain
is normalized from physical length to the source unit interval in
`alignedTile`. These constructions use arbitrary real lengths, not a finite
calibration or an assumed certificate. Endpoint star uniqueness forces the
refinement assignments to equal the actual source/target labels.

`H4Closure.geometryBinding` chooses the already-proved geometric refinement
and supplies the constructed alignment for *all* original edges; its
`edgeSums` field is proved, not requested as an input. It composes with
`h4OfGeometryPaths` and its equivariance theorem. Finally `H4Closure.h4`
and `H4Closure.h4_equivariant` choose a small positive collar internally
and identify the rational Barge–Diamond model with rational Čech H¹ of
the actual ordinary hull under the original primitivity, expansion and
bijective-inflation hypotheses.

### Evidence and replay

The independent bounded calibration `check_alignment.py` reads the actual
compressed collar chart using the existing independent classifier in the
collar-path archive. It constructs literal marked times, validates the
ordered labels at exact endpoints, checks uniform source-star memberships
at all target-node breakpoints and the interiors between them, and checks
each prefix invariant in the oriented nerve-edge basis for three distinct
selection rules. The 1,054 calibration substitutions are the earlier
constant-length-two and weighted length-row domains, not the whole
primitive Pisot class. Equivalent geometric profiles are cached; counts
report occurrence incidences rather than distinct execution profiles.

```sh
python3 archive/2026-12-05/h4-edge-sums/check_alignment.py | diff -u archive/2026-12-05/h4-edge-sums/alignment.expected.txt -
# After provisioning the same pinned fresh project and prerequisites as #695:
bash archive/2026-12-05/h4-edge-sums/replay.sh proof/PscVerif /tmp/h4-edge-sums-fresh
```

Exact results: 1,054 substitutions, 3,162 tile paths, 4,838 flap paths,
43,992 oriented target subedge incidences, 722,622 overlapping-interval
prefix comparison incidences, 24,000 uniform-assignment incidences across
45 distinct geometric profiles; largest chosen uniform mesh = 96
segments. All five negative controls pass. This is independent bounded
calibration, not native Mojo acceptance or proof of the real-parameter
construction. No new canonical executable kernel is proposed.

The replay retains the original 116 + 30 archived endpoints, compiles eight
new modules and requires 63 named new standard-axiom receipts, with exact
source digests. The original pinned Lean release is 4.34.0-rc2 and Mathlib
commit is `4edb0dbaa3b3cf729d86d1e2f035474d5ae2ac09`. Fresh dependency
build and independent replay are reported separately from native Mojo and
hosted acceptance.

### Negative controls

Changing the order of traversals can preserve a scalar cochain sum;
the ordered list check must still reject that change. The finite replay
also refuses missing repeated occurrences, a reversed orientation,
an omitted interior flap, and inclusion of the neighboring target star
at an exact subdivision vertex. The verified predecessor retains
same-label flap, transient-flap, noninjective doubling, enlarged-language
and geometric-vs-homotopic inverse-history controls. The proof's strict
overlap tests must not credit boundary-only contacts.

### Non-claims / remaining gates

Formal H4 is complete at the explicit bijective-inflation scope. No
unconditional recognition theorem, H3 hypotheses, rank-two extraction,
C4, BH, R(4) or PSC closure is claimed. The written literature application
of recognition remains distinct from a source-bound Lean proof of
recognition. Governed registration is not changed before hosted acceptance.
The native H1/AP gate remains intact; its local locked package fetch was
blocked by a conda tunnel error and is not credited as a native pass.
