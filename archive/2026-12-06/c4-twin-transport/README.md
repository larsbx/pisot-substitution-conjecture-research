# C4 twin transport and stack/rank-three reduction

**Status: local archived candidate, not a governed C4, H3-wall or PSC closure.**
Base: 72cbed68132b63b668082706d266f9f350aa9ec7 (tree
2c465e3d5c8b2d27a584097bcf1b543b3e896bd8, merged H4 #696).
Explicit expanding geometry, primitivity and bijective inflation are retained.
Rank refers to the concrete compatible-history realization; its equality with
the maximal equicontinuous-factor fibre is not presumed.

## Results

- `C4FibreGap`, `C4ClosedFibre`: a bounded lattice lift separates unequal
  overlapping tile starts uniformly; fibre-disjointness is closed in the
  ordinary hull, invariant under common translation, and implies nonproximality.
- `C4PartnerTransport`, `C4RankTwoAnchor`: primitive-supertiles give minimality.
  A nonproximal pair has no shared tile at sufficiently deep desubstitution
  levels. Compactness then produces a pair disjoint at **every** forward
  inflation level, and minimality transports existence to every tiling.
- `C4StableUniqueness`: expanding an interval with no eventual coincidence
  in two candidate partners produces a cluster triple of disjoint members in
  one fibre, forbidden at rank two. Thus the two partners have dense eventual
  coincidence. If stack separation (dense eventual coincidence in a fibre
  implies equality) holds, the partner is continuous, free, involutive and
  commutes with inflation and translation.
- `C4UniformRecognition`: the finite union of the exact tile-start fibres is
  compact. Uniform continuity of desubstitution on this transversal gives a
  recognition radius for arbitrary origins. Consequently agreement on
  `(-βr-C, βr+C)` descends to agreement on `(-r,r)`, with one C>0.
- `C4StackSeparation`: recognition losses form a geometric series;
  one may take D=C/(β-1). Agreement to radius β^n(r+D)-D at depth n
  descends to agreement to radius r. If every point lies in the interior
  of the level common-tile set for some n, compactness supplies one common
  n for a whole bounded interval, and then the two original tilings are
  equal. This proves the all-eventual implication independently of the
  rank and of the stack quotient. Dense eventual coincidence plus exact
  interval agreement between common cuts exhausts the entire line; forward
  invariance reduces that interval hypothesis to a single-level statement.
- `C4IntervalWords`: every finite interval between actual tile vertices is
  read as a literal word of positive-length tiles. Recursion decreases a
  bound in units of the minimum length. Equal words imply exact geometric
  agreement on the open interval; the end vertex is not extended past b.
- `C4StackPathBinding`: finite-degree path congruence for different source
  alphabets, the existing graded word-separation theorem and literal raw
  expansions reduce interval rigidity to a finite certificate: return
  paths, raw-word expansions, equal stack path, linear terms, and
  per-edge label agreement through the maximum word length. This is
  a consumer, not a construction of the actual return/stack graph.
- `C4LiftObstruction`: a continuous real lift of the anti-phase difference
  along an involution is impossible on a nonempty connected hull.
- `C4EigenphaseSaturation`: connected time prevents a continuous path from
  moving within a finite circle torsion subgroup. If m times a phase is an
  eigenphase plus a continuous real correction (m>0), subtracting the
  correction divided by m gives an actual eigenphase of frequency η/m.
  Thus even m is handled without dropping the half-turn. A uniformly
  continuous eigenphase is constant on every regionally proximal pair.
- `C4PhaseClassRank`: rational coordinate denominators are cleared by an
  integer product. A compact-flow eigenphase with a continuous real lift
  has zero frequency; three rationally independent frequencies produce
  independent classes given the zero-class-to-real-lift comparison.
  At rational dimension three those classes form a basis. The saturation
  argument then supplies the dimension-three anti-phase obstruction.
- `C4HullRankWall.rank_two_wall_of_sources` composes the above on the
  ordinary hull, with the unconstructed source bindings explicit.

## Actual H4-bound rank-three wall (next increment)

- `C4PhaseGeometry`: all sufficiently close starts in one concrete fibre
  overlap, so the bounded lattice displacement gap separates the union
  of start vertices. For ε = δ/10, at least one of the samples at 0 and
  3ε has both origin tiles buffered from their seams.
- `C4BufferedOrientation`: compare origin tile labels first and starts
  second. Buffered orientations have disjoint closures: ordinary patch
  shifts preserve the labels, and the fibre gap prevents reversing the
  strictly ordered starts. Urysohn separation, antisymmetrized by the
  actual stable involution, supplies a continuous odd real observable
  nonzero on buffered pairs.
- `C4AntiPhase`: the observable and its 3ε translate never vanish
  simultaneously. Normalize their complex combination and use the
  circle/quotient homeomorphism. This constructs the continuous
  anti-invariant half-turn for the actual unique stable partner, with
  simultaneous vertices allowed. No abstract covering phase or H²
  vanishing premise is needed.
- `C4ActualEigenphases`: the three zero-history torus coordinates of
  the actual geometric realization are continuous eigenphases with
  frequencies P.u i. The rational incidence matrix has the same
  orientation as the real geometry. Its irreducible cubic characteristic
  polynomial has β as a root. Coprimality and evaluation show that
  1,β,β² are rationally independent; the span of the actual right
  eigenvector entries is closed under multiplication by β, so the three
  actual frequencies are rationally independent.
- `C4CircleCharts`, `C4CircleCocycle`, `C4CircleClass`:
  use quotient charts with real oscillation below 1/4, compactness
  for finite covers, integer transition differences on overlaps and
  the actual finite-cover Čech H¹ of H4. Differences of lifts are
  constant on each overlap even if it is disconnected. Refinement
  preserves the nerve cocycle, comparison of two lift choices is
  a coboundary on their common refinement, and adding lifts proves
  additivity. The resulting `phaseClass` is an additive homomorphism
  into `CechH1`, not an abstract replacement group.
- `C4CircleKernel`: a zero class becomes a rational coboundary on a
  finite refinement. Taking floors of the rational vertex values
  preserves their integer differences, so subtracting those integral
  corrections glues a continuous global real lift. Conversely a
  real-lifted phase has zero class. This avoids an assumed integral
  cohomology comparison or torsion-freeness theorem.
- `C4ActualRankWall.rank_two_wall_actual`: the conditional rank-two
  obstruction now refers directly to the H4 ordinary-hull rational
  Čech dimension. The anti-phase, phase-class map, zero-class kernel,
  independent frequencies and rank argument are all supplied.

## Remaining obligations

1. Construct the actual proper-return and stack quotient presentation for
   a nonunit cubic; prove occurrence-level raw/stack path commutation,
   length binding and all required finite-degree label comparisons using
   the existing Sylvester and graded-lift theory. This supplies
   `IntervalCertificate` for every same-fibre dense-eventual pair and
   every common-cut interval. Nonunit spectral separation is not a
   substitute for this source binding.
2. The eigenphase-constancy alternative is now discharged below; full
   regional-proximality identification is not asserted.
3. Exclude the finite strict systems extracted from actual common-cut
   geometry below. The dimension ≥4 case and general rank/unit cases
   are not closed.

## Literal twin geometry and strict carrier

- `C4TwinAsymptotic`: compactness gives an exact-window entourage for
  every uniform entourage. In a common fibre, ordinary small patch
  translations can be aligned using the uniform start gap; sufficiently
  close origin tiles are then literally equal. Exact proximality implies
  equality in the concrete realization. The stable involution consequently
  preserves exact right and left asymptoticity.
- `C4CommonCutRecurrence`: a common start cut persists near its location
  under paired ordinary patches, even with unequal labels. Primitive
  minimality and a finite open subcover transport a common cut to a
  uniformly relatively dense set in every twin. Positive separation
  makes the next cut an actual vertex, and gaps are at most 2K.
- `C4CommonCutWords`: irreducible cubic incidence implies rational
  independence of positive actual tile lengths (the expanding root has
  degree three). Equal interval lengths give equal letter counts; internal
  common cuts are exactly balanced proper prefixes. Consecutive cuts
  therefore read irreducible balanced blocks, and conversely.
- `C4StrictCarrier.exists_strictSystem_of_shared_vertex`: collect every
  two-track literal read between consecutive common cuts. The uniform gap
  and positive minimum tile length bound both word lengths. Disjointness
  rules out equal words. Actual inflation and the canonical reduction
  concatenation identities bind every child to an actual common-cut
  interval; no child-closure hypothesis is used. Thus a common vertex
  forces a finite, nonempty strict system.
- `C4TwinAssembly.twinOfUniqueNoStrict`: supplies the existing actual-hull
  `Twin` interface, including both exact asymptotic fields and vertex
  disjointness, from the explicit unique-stable-partner and no-strict-system
  inputs. Neither of these inputs is asserted universally here.

The previous exact-asymptotic and finite-carrier extraction obligations
are discharged at this conditional scope. Remaining mathematical inputs:
actual local return/stack quotient and graded-label binding for uniqueness;
and strict-system exclusion for the relevant substitution class.
The rank-three wall and higher-dimensional seam theorem are conditional;
general ranks and unit cases remain open.

## Concrete eigenphase constancy and local stack quotient (next increment)

- `C4ReturnClasses`: actual seam links join a letter end to an observed
  successor start. Along a literal supertile the difference of a seam-component
  indicator on starts and ends telescopes and has absolute value at most one.
  Normalized literal count columns converge by Pisot contraction to the
  Perron row times the initial length. Irreducible incidence gives independent
  frequencies, so start and end of each letter lie in the same component.
  One actually placed primitive supertile then connects all letter starts.
- `C4EigenphaseFibre.phase_eq_of_fibre`: align equal-label tiles at their
  interior midpoints and inflate; uniform continuity gives a vanishing phase
  difference. Seam links and their finite transitive chains force all scaled
  letter-length phases to converge to zero. This extends to integral lift
  differences uniformly over their finite bounded set. Comparing successive
  desubstitution levels and inflating back proves equality of **every
  continuous circle eigenphase** in a concrete compatible-history fibre.
  No MEF identification, regional proximality, or determinant parity is assumed.
- `C4EigenphaseWall.no_unique_stable_partner_dim_three` and
  `rank_two_wall_stack_only`: dimension three rules out the unique stable
  partner interface; the rank-two obstruction requires only the actual
  interval path certificate (in addition to the standing hull hypotheses).
  The separate maximal-factor/regionally-proximality input has been removed.
- `C4StackRelation`: bounded lattice lifts give a finite set of overlapping
  start offsets. Nearby same-fibre pairs have aligned patch shifts even
  when their common fibre differs from the center fibre. This proves that
  same-fibre dense eventual coincidence is a closed equivalence. Its actual
  quotient is compact Hausdorff and carries continuous translation and
  bijective continuous inflation.
- `C4StackCells`, `C4LiteralStackPaths`, `C4StackInflation`,
  `C4StackSubstitution`: class members are finite, their union of cuts
  is uniformly separated, and normalized covering labels form a finite
  alphabet. Consecutive cuts determine positive cell lengths and literal
  finite shared paths, invariant under choosing a class representative.
  Every inflated cell's descendant labels and cuts follow from the literal
  substitution of its covering tiles; the induced finite length substitution
  matches every represented occurrence. This is the **global class-overlay
  alphabet**, not yet a continuous factor to a substitution hull.
- `C4CollarStackLink`: the distinction from Barge's local stack construction is
  explicit. The relation projected from the actual global equivalence to
  H4's collar graph is closed. Its equivalence closure gives dense eventual
  agreement throughout the whole collar between arbitrary representatives.
  The projected links descend under actual H4 inflation. See Barge (2015),
  arXiv:1301.7094, Lemmas 10–11 and Theorem 12 (local transitive closure);
  we do not identify this graph with the global class-overlay substitution.
- `C4CollarChainBound`, `C4BoundedChainQuotient`: an explicit
  `NoSmallDenseShift S (ε/2)` condition says that sufficiently small nonzero
  self-shifts cannot be densely eventually coincident on a window.
  Conditional on this, a finite flow-box cover uniformly bounds all local
  chain components. A finite growth argument bounds shortest relation words;
  the transitive relation is then closed, with a compact Hausdorff quotient
  and continuous inflation.
- `C4ChainFibreBinding`, `C4StackInverseLimit`: every exact-collar link
  contributes a stable lattice-lift difference bounded after inflation
  by C ρ^n times a uniform constant. For a chain of at most N links the
  bound is (2N+1) times that constant, so equality at every inverse level
  implies literal equality in the concrete realization. Local density
  expands to arbitrary windows. These two facts identify the equality
  kernel of the chain-collar history with the actual global stack relation.
  Under the no-small-dense-shift condition, the resulting stationary
  inverse limit is homeomorphic to the actual quotient, equivariantly
  for inflation. No finite graph or cohomology spectral assertion is inferred
  from finite class cardinality alone.

## No-small-dense-shift geometry (next increment)

The geometric obstruction is reduced to one standard topological-dynamics
input, not to an assumed absence of shifts.

- `C4LocalDensePeriods` proves local dense eventual coincidence is preserved
  by integer multiples with a controlled displacement budget and by positive
  inflation powers. Arbitrarily small nonzero local periods at a single
  tiling produce dense periods arbitrarily near any bounded displacement in
  an arbitrarily large inflated window, with the *same* inflated tiling for
  all desired displacements in that window.
- `C4NoSmallDenseShift` derives bounded exact patch recurrence from actual
  primitivity and compactness. One exact regional bridge for a forward-disjoint
  pair contradicts arbitrarily small local periods anywhere: place both
  regional witnesses in the common inflated window, choose a period near their
  common-translation time, and chain dense eventual coincidence through the
  common exact remote patch. The contradiction is a literal shared tile at
  a forward inflation level.
- `C4MeyerExactBridge` derives bounded stable-projection lifts for all actual
  start displacements, without assuming the two regional approximants
  themselves lie in a single fibre. A finite lattice ball separates their
  sufficiently small remote start differences when their origin starts
  are prescribed by a concrete-fibre pair. Ordinary RP witnesses can therefore
  be aligned exactly both at the origin and at the remote common patch.
- `C4PhaseDetectionBinding` verifies that ordinary RP implies equality of
  every compatible-history torus coordinate. In the converse direction the
  sole unformalized topological input is `EigenphaseDetectsRP S`.
  The previous kernel theorem `phase_eq_of_fibre` supplies all its premises
  for equal concrete fibres. The rank-two no-small-dense-shift theorem and
  actual stack-quotient history homeomorphism then follow.

### Mathematical source binding versus Lean closure

For a compact minimal real flow, the classical invariant-measure theorem
of McMahon identifies regional proximality with the equicontinuous
structure relation (Auslander–Greschonig–Nagar, *Reflections on
Equicontinuity*, Proc. AMS 142 (2014), p. 6). A minimal equicontinuous
abelian action is a compact abelian group rotation; the continuous characters
separate points by Pontryagin duality (e.g. Kellendonk–Lenz,
*Equicontinuous Delone dynamical systems*, and the standard compact abelian
group character-separation theorem). These characters composed with the
factor map are continuous circle eigenphases. The actual hull is compact
Hausdorff and primitive real-translation minimal; the acting group is abelian.
Thus equality of every continuous circle eigenphase implies RP. Combined
with the preceding formally proved geometric results, this supplies the
**written mathematical** no-small-dense-shift theorem under the standing
rank-two hypotheses. It is not yet kernel-closed: `EigenphaseDetectsRP`
is an explicit premise and is not an axiom, assumption concealed by
notation, or governed theorem.

Sources:
- https://www.ams.org/proc/2014-142-09/S0002-9939-2014-12034-X/S0002-9939-2014-12034-X.pdf
- https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B5574C84B560DEA18A925F897F59E001/S0008414X00001656a.pdf/div-class-title-equicontinuous-delone-dynamical-systems-div.pdf
- https://arxiv.org/abs/1301.7094 (Theorem 7 and Lemma 10; compare the one-dimensional argument).

### Remaining closure obligations

1. Kernel-certify the standard phase-detection input `EigenphaseDetectsRP`.
   The written no-small-dense-shift proof and its geometric Lean consumer
   are now established; the conditional topological source binding remains.
2. Build the finite **local** chain-collar edge graph and its literal
   occurrence-path projections (or proper-return presentation), establish
   cohomology injection and edge spectra, and bind the nonunit graded
   label lifts through the finite-degree cutoff. This is the remaining
   `IntervalCertificate` construction, not supplied by the global overlay
   alphabet or the conditional quotient homeomorphism.
3. Exclude the finite strict carriers at rank two, consume the Twin/ER
   residue and close the remaining higher-dimensional cases. General
   rank ≥3 and unit determinant routes remain separate. Neither C4 nor PSC
   is declared closed.

## Replay

`replay.sh PINNED_PSCVERIF_PROJECT FRESH_OUTPUT_DIRECTORY` builds the
required dependency targets, copies exact candidate sources, compiles the
archive, audits the listed endpoints using the existing standard-axiom
receipt checker, and verifies original/copy hashes.

Negative controls: triangle-free need not imply unique partner; the
disconnected half-lift model; dense punctured line is not the whole line;
distinct positive words cannot have a valid shared-path certificate;
degree-two observations need not distinguish words; even multiplication
erases a half-turn. The identity circle winding has nonzero actual rational
Čech class, while a real-lifted constant has zero class. No runtime change or new numerical experiment is
claimed. Existing Mojo-first and independent replay gates are unchanged;
hosted acceptance and governed registration are not claimed.

## Actual finite chain-collar graph and real-lift descent (December 6)

Under the explicit no-small-dense-shift bound, the marked physical
tile and flap equivalence is exactly a finite union of closed, oriented
translation segments. This includes isolated endpoint identifications.
Finite bounded chain composition, saturation of the segment endpoints
and the consecutive-piece lemma identify whole open edges with identical
normalized coordinates. The actual images of cuts and midpoints supply
finite vertex and edge types; the interval-cell quotient is homeomorphic
to the actual chain-collar quotient (`actual_finite_graph`), retaining
loops and parallel edges. No abstract matched-dimension graph is used.
The rank-two instantiation still requires the formal
`EigenphaseDetectsRP` theorem.

Independently, `stack_real_lift` shows that a continuous real lift of a
circle function pulled back from the stack descends to the stack itself:
its integer difference is constant along common translates, and compactness
and primitive minimality propagate that difference to both extrema of
the real lift, forcing it to vanish. Consequently
`stack_phaseClass_zero_reflect` reflects zero for circle-represented
rational Čech classes. No graph hypothesis is needed for this result.

Outstanding: represent an arbitrary rational Čech class by a circle
function after clearing denominators, bind actual graph bonding paths and
cohomology maps, and prove the remaining stack/strict-carrier exclusion
with its literal word and graded-label data. The formal detection premise,
unit and higher-rank cases, and governed C4/PSC promotion remain open.

## General rational pullback injectivity (December 6 continuation)

The arbitrary-class representation and pullback-naturality obligations
in the preceding entry are now discharged in Lean.

- `phaseClass_natural` identifies the actual Čech pullback of a circle
  class with the class of the composed continuous circle function by
  literal pullback of local lifts and their nerve cochain.
- `rational_class_represented` represents a positive integer multiple
  of every rational degree-one Čech class by a continuous circle map on
  any compact Hausdorff space. A finite nerve representative is cleared
  of denominators; a subordinate partition of unity gives local real
  primitives with exact integer transition differences. These glue
  modulo one. A genuine finite narrow refinement proves the resulting
  circle class equals the original scaled class.
- `stack_pullCech_injective` proves injectivity of the actual rational
  Čech pullback from the stack hull to the ordinary hull under explicit
  primitive expansion and bijective inflation. It combines the above
  with stack real-lift descent. It does not require the no-small-shift
  premise, finite graph realization, eigenphase detection, or a chosen
  circle representative. This is a theorem for the existing ternary
  `LengthSubst (Fin 3)` stack construction, not a universal C4 theorem.

The remaining C4 work is the actual bonding-path/cohomology binding,
the general eigenphase-detection premise, and the stack/strict-carrier
exclusion with literal word and graded-label data. Unit and higher
rank cases and governed promotion remain open.
