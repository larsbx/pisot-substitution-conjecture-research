# H4: the ordinary hull and rational Čech cohomology

Started at `ee096d1dc5621d94254790148fea129173d55afe` (merged #692).
First reconciled base: `7b92dbf600883f1e7778ba05adcb7a8c6c305a29`, tree
`d7af2ee5043832505ee1ae636854ef42a4983b4b` (merged #691). Current integration
base: `6727b0e8d132e03b316cdc3e245089e41f90c7b5`, tree
`c8de9238921fb9befafd51aff73a6cefe16c4faf` (merged #694). The intervening
tree-phase/collar-path archives and ledger were preserved. All governed
proof dependencies and native calibration sources are byte-identical
between these bases. #693 is a separate written checkpoint, not a source
dependency or a replacement for this compiled continuation.
This is a proposed archived continuation of [the H4 foundation](../../2026-12-02/h4-foundation/README.md).
The [source decision](../../../docs/c4-h4-hull-cech-stop-go-2026-12-05.md)
records the published Barge–Diamond construction and its assumptions.

**Mathematical result (written, source-bound).** Let `S` be a length
substitution on a nonempty finite alphabet, with nonempty images, positive
lengths, `β > 1`, a common all-letter supertile level, and bijective inflation
on the legal hull. There is an inflation-equivariant rational linear
isomorphism

\[
  \operatorname{BDH1}(\operatorname{ofSubst} S)
    \;\cong\; \check H^1(\operatorname{LocalHull} S;\mathbb Q).
\]

This is the H4 identification under the ordinary recognizable substitution
hypotheses; it is a specialization of Barge–Diamond, not a novelty claim.
The proof below includes the finite-graph cohomology comparison, rather than
assuming a hull/model isomorphism. **Kernel boundary:** the new Lean modules
construct the ordinary hull inverse limit, the actual finite labelled graph,
the rational finite-cover Čech theory, its stationary continuity and homotopy
invariance, exact cell-image geometry, and the finite graph Čech comparison
through concrete cofinal star covers and their oriented subdivision sums.
In particular `actualStageIso` is constructed, not assumed, and
`compressedBond_mesh_refines` proves existence of a geometric refinement of the
pulled-back target star cover. The single remaining finite-stage formal
step is to prove the literal path sums of such a refinement, as specified
by `GeometryPathBinding.edgeSums`. `h4OfGeometryPaths` and its equivariance
theorem consume exactly that binding. Do not reclassify H4 as wholly
Lean-certified until the path-sum witness is constructed in Lean.

## Assumptions and hypotheses

Use the same `LengthSubst`, `Hull`, `LocalHull`, and `ofSubst` as the
governed code. In particular `Hull` is a set of placed labelled half-open
intervals which tile the line and are legal in the sense of bounded patches
inside substituted words; `LocalHull` is the ordinary local topology, not
the exact-agreement metric. Write `Φ = inflate S`, `ℓ_a > 0`, and use the
length identity `sum ℓ(σ a) = β ℓ_a`. Finite alphabet and `β>1` give a
nonempty compact ordinary hull with Hausdorff topology by the existing
theorems. Bijective inflation gives `inflateHomeomorph`. A common all-letter
level is the explicit `hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e`.

The hypothesis of recognition is not automatic for every expansive
nonerasing substitution. On the usual primitive irreducible Pisot class
of degree at least two it follows by the published primitive aperiodic
recognizability theorem. Here is the source binding for that application.
A finite consecutive block in a legal placed tiling lies in a single
supertile by taking a sufficiently large open window; abutment and positive
lengths make its labels a contiguous factor. Conversely, a bounded window
of a tiling with all blocks in the ordinary substitution language meets a
finite consecutive block of tiles (the minimum length is positive), and
an occurrence of that block in a supertile matches its placed coordinates
after one translation. Hence the carriers agree with the conventional
language hull. The ordinary small-translation topology is given by
`nhds_patch_basis`. Primitivity gives minimality, by the existing patch
recurrence argument. If the symbolic hull were periodic, it would consist
of one finite orbit of primitive period word `w`. The repeated word
`σ(w)` must have the same primitive period up to cyclic rotation. Its
length in letters is an integer `k` times that of `w` and its Parikh vector
is `k Parikh(w)`. Applying the length eigenvector gives `β = k`, impossible
for an irreducible incidence characteristic polynomial of degree greater
than one. Thus the primitive irreducible Pisot substitutions in question
are aperiodic. Equivalently use Solomyak's unique-composition theorem
for the marked intervals: finite local complexity is established in
`finite_local_complexity`, a finite nonempty primitive alphabet has a
periodic inflate-tiling as in the existing hull seed construction, and
one positive power gives the fixed-tiling setting of his Lemma 2.1.
That power is injective by Theorem 1.1, hence so is the original
inflation. This is the geometric version of Mossé recognizability.
Surjectivity follows because
its nonempty compact image is closed and translation-invariant (rescale the
translation by `1/β`), in a minimal hull. This paragraph is a written
application of recognition, not a new Lean proof of Mossé's theorem; the
Lean endpoint retains `hR : Bijective inflateH` explicitly.

Neither `Twin S`, `EventualRange S`, nonsingular incidence, Pisot
contraction, nor a coincidence-rank premise is used in the H4 comparison.
The H3 dimension and Theorem R threshold additionally need the existing
H3 connectivity and incidence hypotheses; they do not derive ER or Twin.

## Derivation / reduction

### 1. Exact open-collar quotient and inverse histories

Fix `ε>0` with `2βε < min_a ℓ_a`; for instance choose
`ε = min_a ℓ_a/(4β)`. Set `δ=βε`. Write `p(T)` for the equivalence class of
`T` under agreement on `(-ε,ε)`, where a tile counts precisely when its
half-open support intersects that **open** interval. Equality of classes
is equality of the entire placed patch, not a count comparison. This is
`Collar S ε` and `project`.

The agreement relation is closed on the product of ordinary hulls. If a
tile of a limiting tiling meets the open collar, choose a point strictly
inside that tile and the collar. For tilings in sufficiently small
ordinary neighbourhoods the two small translations preserve this point's
containment. Agreement of the approximating pair gives a copy of the
tile at arbitrarily small offsets in the other limit. Positive lengths
and uniqueness of the tiling at an interior point force the offset to
vanish (`mem_of_approx`). The symmetric argument gives agreement. A
closed equivalence relation on a compact Hausdorff carrier has a closed
quotient map and Hausdorff quotient: the saturation of a closed set is a
projection of a closed set from a compact product, and disjoint compact
fibres can be separated by disjoint saturated open neighbourhoods. Thus
the approximant is compact Hausdorff.

The expansion lemma for literal tilings sends agreement on radius `ε` to
agreement on radius `βε`. It follows that `pΦ` descends to a continuous onto
map `F` of the approximant. Its domain and codomain are the same quotient.
For a tiling `T`, write `p_n(T)=p(Φ^{-n}T)`. Compatibility is
`F p_{n+1}=p_n`. The map

\[
T\longmapsto (p_0(T),p_1(T),\ldots)
\]

is continuous and injective by the archived expanding-collar separation
theorem. For any inverse history `(x_n)`, the nonempty closed fibres
`{T : p_n(T)=x_n}` are nested. Compactness gives a point in their
intersection, proving surjectivity, including infinite histories. A
continuous bijection from compact to Hausdorff is a homeomorphism. Its
equivariance is with the shift `(F x_0,x_0,x_1,...)`. These proofs are
implemented in `H4StationaryTopology` and `H4CollarHull`.

### 2. The graph is exactly the model's graph

Every tile and every legal seam is realized in a hull tiling. Given a
legal occurrence in a level-`m` supertile of `a`, take a translated
level-`e+m` supertile in a hull tiling. Its level-`e` ancestor contains `a`
by the common all-letter level, and the descendant occurrence follows
by literal inflation. Conversely an actual seam is legal by the defining
bounded-patch property. Thus the seam language is exactly `legalSeams S`,
not an arbitrary flap-closed superset.

For each letter `a`, take a tile interval with coordinate
`t ∈ [ε,ℓ_a−ε]` and patch `{(a,−t)}`. For each legal seam `ba`, take a
flap interval with `s ∈ [−ε,ε]`; for `−ε<s<ε` the patch is exactly
`{(b,−s−ℓ_b),(a,−s)}`. At `s=−ε` the right tile only touches the
excluded right collar boundary and the patch is the end of the `b` tile;
at `s=ε` it is the start of the `a` tile. There cannot be a third tile in
the collar, since `2ε<min ℓ`. All patches fall into these cases. Choose
one actual tile/seam anchor per edge and move it continuously by the
coordinate. Different choices give the same class. The disjoint union of
these finitely many closed intervals maps continuously and onto `Collar`.
Tile patches determine the label and coordinate; a two-tile patch uniquely
determines the ordered labels and seam because the right start is strictly
greater than the left. Consequently the only identifications are precisely
the named endpoints of `bdSrc (ofSubst S)` and `bdTgt (ofSubst S)`.
The induced bijection is a homeomorphism by compactness and Hausdorffness.
`H4GraphRealization` and `H4StandardGraph` prove this with the actual
half-open placement, including a comparison to the standard normalized
interval gluing.

### 3. The cellular replacement and its exact path action

The geometric bonding map `F` need not take vertices to vertices. Define
on every tile interval `a` the compression

\[
 h_a(t)=\varepsilon+(\ell_a-2\varepsilon)
  \max(0,\min(1,(t-\delta)/(\ell_a-2\delta))).
\]

On flap intervals use identity. The two endpoint values are fixed, so
the maps glue to a continuous `h` on the graph. Straight-line interpolation
between identity and this coordinate map is continuous, stays within each
tile interval and fixes its endpoints. Set `G=hF`; this is homotopic to
`F`, not asserted to have the same inverse-limit space. Lean constructs
the full descending homotopy in `H4CellularGeometry` and proves equality of
its induced Čech H¹ pullbacks.

For an input tile `a` at `t∈[ε,ℓ_a−ε]`, the inflated parent contains the
whole collar because `βε≥ε`. The patch is exactly the restriction of
`place (σ a) (−βt)`. As `t` goes from left to right, the origin moves in
the forward direction from distance `δ` inside the first child tile to
distance `δ` before the end of the last child tile. On every interior
child it traverses the whole tile and the legal flaps between adjacent
children. Compressing the two end strips at distance at most `δ` maps
the initial and final points to the first tile's start vertex and last
tile's end vertex. Since `2δ<min ℓ`, even a one-letter image is traversed
in full after compression. The compressed map is nondecreasing along
each traversed edge, with possibly constant pauses. Thus the oriented
path of `G` on tile `a` is exactly the alternating list of tile edges
of `σ a` and flaps of its consecutive letter pairs, once each **with
occurrence multiplicity**.

On flap `ba`, actual inflation places the last child of `b` and first
child of `a` against the cut at `−βs`. The whole collar is contained
in these two tiles because `|βs|≤δ` and both lengths exceed `2δ`.
The portions outside the child flap are precisely the two tile strips
collapsed by `h`; the path crosses the flap `last(σ b),first(σ a)` once
in its orientation, with constant initial/final portions. The geometric
patch formulas are `inflated_tile_patch` and `inflated_seam_patch`; the
endpoint-map and legal-pair properties are the existing
`BargeDiamondPresentation` theorems. The written path calculation shows
that the cellular pullbacks are:

* On 0-cochains, evaluate at the start of the first child or end of the
  last child (`bdMap₀`).
* On 1-cochains, sum the values on the oriented literal child path, for
  tiles, and evaluate the single terminal/initial flap, for seams
  (`bdMap₁`).

This is the same sign convention `target−source` as the model.
The already-proved `bdMap_commute` makes this a quotient map `bdH1Map`.
In particular a flap that later disappears from the eventual subgraph
still counts on a literal path at the finite stage. It is not erased by
replacing the finite complex with the eventual subgraph prematurely.

### 4. Degree-one Čech cohomology and continuity (Lean construction)

For a finite indexed open cover `U` use rational functions `c(i,j)`
vanishing on empty pair intersections and satisfying
`c(i,j)+c(j,k)=c(i,k)` whenever the triple intersection is nonempty.
The repeated-index cases impose zero diagonal and antisymmetry; these are
exactly alternating simplicial 1-cocycles of the nerve (extended by zero).
Quotient by `δb(i,j)=b(j)−b(i)` on nonempty intersections. If a refinement
has two index assignments `r,s`, the pullbacks differ by `δb` with
`b(i)=c(s(i),r(i))`: expand the two triangle identities at any point of
the finer intersection. Hence the induced quotient maps are independent
of the assignment, compose, and give a directed system of actual finite
open covers. Finite covers are cofinal among all open covers of a compact
space; unused empty or duplicate indices do not alter the limit, since
they admit mutual refinements with the cover without them. This is the
usual rational degree-one Čech group, not a new name for `BDH1`.

For the compact hull, at any point of an open set some sufficiently late
entire stage fibre lies inside it. Otherwise nested nonempty closed
stage fibres meeting the complement would produce another point with
identical history. The closed stage projection makes a stage-open
neighbourhood whose inverse image is inside that open set. A finite
subcover followed by taking a common later stage (arbitrarily late)
shows that every hull cover is refined by a pullback of a finite cover
of one approximant. Onto stage maps preserve and reflect every finite
intersection of cover members, so their pulled-back nerves are identical.
For surjectivity on Čech classes, refine to such a stage and descend the
representative. For injectivity, represent two classes at one stage
and one cover; equality in the hull direct limit means equality on a
refining hull cover. Refine that cover to a single later stage and
reflect the refinement and equality of the nerve classes through its
onto projection. Thus the classes already agree at a later stage in the
stationary limit. `cechContinuity` implements this argument, not an
assumed continuity theorem. `stationaryToHull_equivariant` checks the
inflation action because `p_nΦ=Fp_n`. Homotopy invariance in
`H4CechHomotopy` uses compactness of the domain to make a represented
class's pullback locally constant in the homotopy parameter, followed by
connectedness of the interval.

### 5. Finite graph comparison (Lean) and path naturality (written)

Here is the finite-graph Čech/cellular comparison, which also follows
from the finite CW comparison and the Barge–Diamond Corollary 3. We give
the direct nerve argument to specify the source and orientation exactly.

Normalize each finite graph edge to an interval of length one and
subdivide it into `m≥3` equal segments; loops and parallel edges now have
distinct internal vertices. Use the open stars of all subdivision vertices:
the vertex and the interiors of its incident segments. They are open in
the endpoint quotient (check on each closed interval), cover it, and two
different stars intersect exactly in the interior of the segment joining
them; no three distinct stars have a common point. Hence their nerve
is the subdivision graph. The `m≥3` control matters: with a loop and only
one internal vertex, two distinct segments can have the same endpoints,
which an ordinary abstract simplicial nerve would identify. `H4OpenStars`
constructs the actual cover for the loop-free labelled BD graph (its two
endpoint tags guarantee no loops); it retains parallel and oppositely
oriented edges, including a tile and its same-letter flap.

Orient each subedge consistently with its original edge. On this nerve,
the degree-one cocycle equations impose no relation on distinct subedge
values beyond orientation reversal; the coboundary is exactly
`target−source`. The map taking a nerve cochain to its values in these
orientations is bijective, since diagonal values are zero, every
nonempty intersection of distinct sets identifies a unique unoriented
subedge and there are no distinct triple intersections. It takes
coboundaries to cellular coboundaries, producing the indicated isomorphism
on H¹ (`nerveCellEquiv` proves the algebra under these incidence conditions).

Subdivision induces the cochain summation map `Σ` along each oriented
original edge. On coboundaries it telescopes to the difference of the
original endpoint potentials. It is onto (put the entire value on the
last subedge), and if its sum vanishes on each edge the cochain is the
coboundary of prefix sums, taking potential zero at original vertices.
More generally subtract the coboundary of an extension of the original
vertex potential first. This proves subdivision invariance. It works
for loops, parallel edges, disconnected graphs and unequal positive
numbers of subedges (the proof is edgewise); `H4Subdivision` proves the
fixed-number statement explicitly.

The uniform star covers at `m=3·2^n` are cofinal. A finite interval graph
is a compact metrizable space; use the path metric with unit edge
lengths on each component, and place distinct components at a positive
distance larger than their diameters. The open stars have diameter at
most `2/m`. A Lebesgue number of a given finite open cover therefore
makes a sufficiently fine star cover refine it. The same cofinality can
be checked directly in the interval charts using compactness of each
interval and the finitely many incident endpoints. `star_cofinal` proves
the latter argument, including a common containing cover member at each
original vertex and radii simultaneous over all incident edges. For doubling a mesh,
send an old vertex to itself and each newly inserted midpoint to the
preceding vertex of its oriented old segment. Each fine open star lies
in its assigned old star: at an old vertex the star shrinks; at a midpoint
it is the open old segment. The induced refinement on 1-cochains gives
one zero contribution and one original contribution on the two pieces of
each old segment. Thus summation to the original edge is compatible
with every mesh refinement. Independence of assignments was established
above; the maps in the cofinal chain are bijective on H¹. Passing to the
direct limit gives the canonical cellular isomorphism with Čech H¹ of the
graph, with permanent edge identities. The abstract stabilization step is
`include_bijective_of_cofinal_stable`. `H4StarRefinement` proves the general
integer-multiple refinement (not merely doubling), `integrate_refine`,
`include_star_bijective` and `finiteGraphCech`. `H4FiniteStage` binds these
to the actual collar quotient by `collarPresentation`, deriving
`actualStageIso`. There is no assumption of finite-stage Čech cohomology
or its dimension in this construction.

This identification is natural for the particular map `G` of step 3.
For a target star subdivision, subdivide each original source edge at all
preimages of target subdivision vertices, including both ends of a
constant pause. The map is a finite concatenation of continuous
piecewise-affine nondecreasing edge traversals and constant portions;
there are only finitely many breakpoints. A source subsegment maps to
one target subsegment, preserving its orientation, or to one target
vertex. Nonconstant traversals can be subdivided further at the internal
target nodes. The endpoint labels of each successive subsegment are the
target subdivision vertices. Its source open star maps inside the open
star of its target vertex: either adjacent interval maps to the interior
of an incident target subsegment (with its other endpoint excluded) or
to the vertex itself. This gives an explicit vertex assignment for a
refinement of the pulled-back target cover by the source star cover.
No graph identification is made from a numerical incidence matrix.

Each oriented source subedge therefore gets exactly the value of its
target subedge, or zero when constant. Summing along the source edge
gives the oriented sum along its full image path; subdivision of that
path does not change the sum. A nonuniform source partition and any
uniform mesh have a common subdivision obtained by taking the union of
their marked points on each edge. The star cover of this common partition
refines both; if needed add more distinct interior vertices before taking
the nerve. Send each newly inserted interior node to the preceding old
node in its old segment, and keep old nodes fixed. Along each old segment
all but one of the refined contributions are zero, and the last is its
old contribution. Thus the original-edge sums are preserved for both
refinements. For the uniform source mesh, existence of a refinement of
the pulled-back target cover follows from `star_cofinal`, as formalized by
`compressedBond_mesh_refines`. The two target assignments on the common
partition pull back the target cocycle with a difference equal to the
coboundary of `b(i)=c(s(i),r(i))` by the two triangle equations above.
At each original source vertex, `G` takes the vertex to an original target
vertex, which belongs to just its own target star. Both assignments must
therefore select that star; the diagonal cocycle value is zero. Summing
the coboundary along **each** original oriented edge is zero by telescoping.
Thus the uniform refinement has exactly the same edgewise sums as the
path-aligned subdivision, even on cochain representatives. No equality
of cohomology dimensions or unsupported path choice is used. This is the
usual natural cellular cohomology pullback for edge-path maps.

It follows that the graph/Čech linear isomorphism `i` from the model's
finite `H1` satisfies `i bdH1Map = G* i = F* i`. This constructs precisely
the `GeometryPathBinding` witness in `H4FiniteStage` at the mathematical
level. Lean already constructs the finite-stage isomorphism and a uniform
geometric refinement. The missing Lean proof is the last nonuniform
path-aligned subdivision, comparison with that uniform refinement and the
edgewise sum identity `GeometryPathBinding.edgeSums` using the literal
placement formulas of step 3. `comparisonOfGeometryPaths` proves the
intertwining once those sums are supplied; the proof does not assume H4
at any point.

### 6. Composition and H3 consumer

Take the stationary direct limit of `i`. It is a linear isomorphism by
the intertwining identity (the inverse of `i` intertwines in the opposite
direction). Compose it with `hullCechLimit`. The resulting isomorphism
is the asserted H4 identification and intertwines the induced inflation
actions, since each stage inclusion and the direct-limit shift do.

Under H3's nonsingular-incidence and connected-ER hypotheses, its
model formula now has the written hull interpretation

\[
\dim_{\mathbb Q}\check H^1(\Omega_S;\mathbb Q)
   = |\mathcal A|+\beta_1(ER).
\]

For three letters this gives `3+β₁(ER)` and the existing Theorem R
cycle inequality iff the hull's rational Čech dimension is at least
four. `cycle_iff_actual_cech` proves the last transport in Lean given
the finite-stage comparison; it does not discharge the comparison by
using a dimension equality. For later signed-action arguments the
equivariant isomorphism, not dimension alone, is needed.

## Evidence and replay

The new modules are archived, not imported into or registered in the
governed proof bank. Their dedicated fresh-candidate replay prepares the
original pinned `PscVerif` workspace, compiles the unmodified dependency
chain and the exact candidate modules, records head/tree and SHA-256
source identities, and checks all explicitly named endpoint axiom
receipts. The canonical inherited finite rank calibration is the Mojo
`test_h1_census` with the independent `h1_census_ap` oracle; this is a
finite calibration only, not a proof of H4. No new Python-only
theorem-support kernel is added.

### Reconciliation of #694's actual collar and H4

The separately merged [collar-path candidate](../collar-path/README.md)
uses equality of literal open patches as its setoid. `H4CollarInterop.sameCollar`
constructs a homeomorphism with the H4 agreement quotient by the identity
on hull representatives, using `collar_eq_iff` in both directions. Its
projection equality and `sameCollar_bond` prove that the two constructions
use the same actual geometric inflation bonding map. `tileRamp_eq_compressed`
and `flapRamp_eq_seam` identify the archived clipped path ramps with H4's
normalized compressed tile and entire flap coordinates, including endpoints.
This is a source binding, not an assumption that the two cohomology groups
are isomorphic. The #694 ramp path totals prove the real primitive increments
of the literal child paths; the bridge from those increments to the actual
nerve-cochain sums in `GeometryPathBinding.edgeSums` is still required.

Local verification, 2026-12-05:

* Lean `4.34.0-rc2`, commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`,
  with the repository's exact package manifest. The unmodified dependency
  build of `PscVerif.BargeDiamondConnected`,
  `PscVerif.PeriodicPartnerLocalAction` and
  `PscVerif.PeriodicPartnerHullPatches` completed 2,240 jobs.
* First fresh exact-source replay at the local checkpoint
  `d67fb376c89abcaff4a8683655caf8f24541c795` (tree
  `c40ddcd26055b9b4250b95948ac66d2afa3ccfa8`): 111 H4 receipts. The
  reconciled replay after #694 compiles both unchanged original H4 foundation
  modules, 17 new H4 candidate modules (including the five interop endpoints),
  both repaired collar-path modules and their exact audit files:
  **116 H4 plus 30 collar-path named endpoint receipts verified**.
  Only `propext`, `Classical.choice`, and `Quot.sound`
  occur, with no `sorryAx`, failed declaration or custom axiom. The gate
  compares copies and checks SHA-256 before/after compiling. This is an
  archived-candidate audit, not proof-bank promotion; the endpoint
  hypotheses described above are still present.
* All four independent H¹/AP oracle tests passed, including the 4,554
  corpus specimens (3,102 / 552 / 720 / 180), published calibrations and
  refusal controls. The original `replay_h4.py` output matched
  `replay.expected.txt` byte for byte.
* The locked local Pixi/Mojo installation could not complete: repeated
  package downloads failed at the conda-forge connection/tunnel (last
  observed `pathspec-1.1.1-pyhd8ed1ab_0.conda`, exit 1 after three retries).
  The native control is **not credited**. The proposed hosted workflow
  runs the pinned Mojo H¹ control before the independent oracle, with
  telemetry disabled. No Python-only result substitutes for the native gate.
* The failed #694 hosted result is not accepted as proof evidence; see
  its [dated repair note](../collar-path/README.md). The new archives are not
  in the governed inventory. Source/pin checks and exact fresh hosted
  verification of the integrated head are separate acceptance requirements.

To reproduce the Lean evidence after provisioning the pinned project:

```sh
cd proof/PscVerif
lake --no-cache build PscVerif.BargeDiamondConnected \
  PscVerif.PeriodicPartnerLocalAction PscVerif.PeriodicPartnerHullPatches \
  PscVerif.PeriodicPartnerHullLeft PscVerif.PeriodicPartnerLocalHausdorff \
  PscVerif.BargeDiamondPresentation PscVerif.BargeDiamondRelative \
  Mathlib.Topology.Maps.Proper.Basic
cd ../..
bash archive/2026-12-05/h4-topology/replay_lean.sh proof/PscVerif /tmp/h4-cech-fresh
```

The second argument must designate a fresh receipt directory, since a
preexisting candidate compilation directory is refused.

## Negative controls

* A nonpositive collar cannot separate inverse histories: radius zero
  identifies everything. One-letter doubling is primitive and expansive
  but fails injectivity of inflation (the existing `doubling_not_injective`).
* Enlarging the Fibonacci legal seam language by the forbidden `11`
  changes the graph; the exact realization theorem must refuse it.
* Collapsing flaps in the inverse-limit space is not allowed. Homotopic
  identity and constant maps of an interval have different inverse limits;
  the latter is a singleton and the former contains all constant histories.
* A refinement choice can change the representative 1-cocycle by a
  nonzero coboundary; equality is only required on the quotient. Empty
  intersections must not generate additional cochain coordinates.
* Subdivision must retain ordered edges and their multiplicities. Collapsing
  a loop or two parallel edges to one unordered pair corrupts the nerve.
  A wrong left/right flap orientation or erasing transient flaps from an
  image path changes the cochain pullback.

## Non-claims / remaining gaps

The mathematical H4 comparison is complete under the stated recognizable
primitive hypotheses, with the finite-graph proof given above. Full Lean
formalization stops at the literal cochain sums for the path-aligned
refinement in step 5, not at an assumed Čech theory, graph isomorphism,
or cofinality theorem. Recognition for
the general irreducible Pisot class remains a published theorem applied in
writing, rather than a formal Lean discharge. No governed promotion, C4,
Twin construction, ER connectivity, Theorem R(4), tree-phase proof, or
universal PSC is asserted. #691 and the #692 rectangle result are unchanged.
