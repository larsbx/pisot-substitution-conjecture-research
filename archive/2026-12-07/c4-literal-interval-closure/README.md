# C4 — actual legal collar and literal interval closure

Continuation of the [stack bonding](../c4-stack-bonding/README.md),
[nonunit tensor separation](../c4-stack-spectrum/README.md) and
[ordered-word graded algebra](../c4-graded-paths/README.md) archives.
This is a research increment at the exact hypotheses below. The local
verification record distinguishes the accepted source-body replay from
the unrun full geometric replay. No claim-governance promotion is made.

## Work shown

### Assumptions and hypotheses

The original length substitution S has a finite nonempty alphabet,
nonempty images, positive real tile lengths ell(a), and the literal
length eigen-equation

$$
\sum_{b\in\sigma(a)}\ell(b)=\beta\ell(a).
$$

For the original-operator singleton-transience argument require
beta>1. For the all-degree separation specialize to the ternary
alphabet and the irreducible rational incidence polynomial with
|det M|>1, where M counts the actual raw image occurrences in columns.
No minimum image length is required for actual legal closure,
physical trace commutation, or the new finite-iterate argument.

The physical interval theorem uses the actual `LocalHull S` type.
Its `Binding` fields are explicitly the witnessed whole-tile paths
on a finite oriented graph, positive physical traces of the inflated
edges, the matching flow–bond identity, the rational coordinate
equations, and the equivariant stationary injection into the actual
Barge–Diamond model. The same-fibre dense-eventual stack relation
must give equality of this actual physical quotient flow. The actual
forward graph candidate is a specialization, not a definition of an
arbitrary factor made to have the required spectrum.

The source decision for eliminating the singleton restriction is
[recorded here](../../../docs/c4-singleton-collar-transience-stop-go-2026-12-07.md).
It retains the earlier literature/hypothesis boundaries.

### Derivation / reduction

#### A. Lift actual legal occurrences through actual inflation

For a triple (l,a,r) at x, its witness consists of the three physical
tiles at x-ell(l), x and x+ell(a) of a single legal two-sided tiling.
The list `located` decorates all positions of a word with its adjacent
letters, storing each start separately. Erasing its collar component
gives precisely `S.place w x`; erasing its coordinates gives the
literal decorated word. An induction on w proves every decorated
occurrence has both physical neighbors whenever the placed word and
the two bounding tiles are present.

Under inflation the left image ends at beta*x, the central image is
placed at beta*x, and the right image starts at beta*(x+ell(a)).
The last and first letters of the outer images actually occur at those
boundary positions by the length eigen-equation and `place_last` and
`head_in_place`. Hence every decorated child is legal in the inflated
tiling. The restriction `legalWord` is closed because of this actual
witness, not an assumed language-closure premise. Erasing it gives
sigma(a), in order, including repeated occurrences.

#### B. Singleton images contribute only transient joint dependence

For a triple cochain g call its rectangle difference at central a

$$
R_g(l,l',a,r,r')
 =g(l,a,r)+g(l',a,r')-g(l,a,r')-g(l',a,r).
$$

The preceding `rectangle` shows that the next pullback has zero
rectangle difference at a whenever sigma(a) has at least two letters.
If sigma(a)=[b], the next difference is that of g at b, evaluated
at the last letters of the two left images and the first letters of
the two right images. Thus a singleton transmits, rather than
creates, rectangle defect.

Choose a finite upper bound L for the lengths. Induction proves the
rectangle disappears at central a by n iterates if beta^n ell(a)>L.
For the singleton branch ell(b)=beta ell(a) exactly, so the induction
hypothesis applies at b with n-1; for an expanding image use the
one-step rectangle identity. Since the alphabet is finite and each
length is positive, one uniform exponent N works.

Consequently the N-fold image of the **original** collar operator lies
in the image of the same central-plus-two-seam lift. For a rectangular
cochain choose a reference letter z and write

$$
g(l,a,r)=g(z,a,z)
 +(g(l,a,z)-g(z,a,z))
 +(g(z,a,r)-g(z,a,z)).
$$

The existing intertwining of the lift with the auxiliary three-block
operator did not require images of length at least two. The auxiliary
annihilator therefore gives

$$
\chi_M(X)X^{m+N}(X^k-1),\qquad k>0,
$$

as an annihilator of the original full collar operator, and exact
equivariant restriction gives one for the actual legal language.
In particular the original collar spectrum has only incidence roots,
zero and roots of unity. In the ternary nonunit regime the earlier
absolute field-norm proof separates it from every ordered tensor
degree d>=2. This route removes the need to pass to a larger
inflation power just to force long images.

#### C. Finite path-graph spectrum through actual BD

The actual `PathMap` and `PathMap.h1` declarations from the prior
stack-bonding source are used unchanged. Its ordered edge list yields
the cochain pullback by summing every child occurrence; its endpoint
walk telescopes against coboundary. The repaired
`C4BDAnnihilator` explicitly identifies the auxiliary flap
pullback when applying the exact-sequence lemma; no new axiom is
introduced to get the old BD annihilator.

On BD cochains the tile-extension map has the flap restriction as
its exact quotient. Incidence and the finite flap function give
the incidence polynomial times a nilpotent/periodic factor. This
annihilator descends to finite BD cohomology and the stationary
direct limit. An actual equivariant injection from the stack limit
restricts that polynomial to the stack limit.

The finite-stage zero inclusion can kill vectors, so the argument
cannot identify finite characteristic polynomials with those of a
limit. In `stage_zero_nilpotent`, the actual BD stable-range
comparison proves every vector lost at stage zero is killed by the
same stabilization power. Multiplying by this power of X repairs
the finite-stage annihilator. The exact vertex/cochain/cokernel
sequence then multiplies it by the annihilator of the finite vertex
function. Thus both transient and periodic graph factors survive:

$$
X^m(X^k-1)X^N\chi_M(X)X^n(X^l-1).
$$

The transpose identity identifies the literal occurrence matrix
with this cochain spectrum. Root support and the uniform tensor
exclusion follow without a semisimplicity or multiplicity premise.
Only the *actual equivariant stationary injection* remains an input;
there is no assumed edge-spectrum bound.

#### D. Literal geometric path commutation, not count commutation

An oriented Trace represents the whole real parametrized path with
strictly positive length for every edge occurrence. Concatenation
respects its actual endpoint vertices. Positive affine transport
sends an edge trace on [0,1] to its physical expanded interval.
The bind-inflation theorem concatenates the actual edge bond paths
of every edge occurrence; it uses the identity

$$
g'(\beta x)=B(g(x))
$$

at every real parameter, the exact single-edge geometric bond
trace and its endpoint map.

Two traces with the same physical function on the same interval
have identical ordered edge lists. Suppose their first stopping
times differ. The earlier endpoint is a vertex, but the other
trace puts that point in the interior of an edge, contradicting the
interior refusal. Their stopping times coincide; the midpoint
injectivity identifies the edge, and induction compares the tail.
The new proof allows different named endpoint vertices at the
outset, avoiding the invalid dependent-elimination premise that
different source edges must already have the same source name.

For a legal whole central tile, one can first trace the actual
inflated edge list or concatenate the actual child whole-tile traces
of its inflated literal image. These are traces with the same
physical function and endpoints. Uniqueness gives the exact
commuting list equation:

$$
\operatorname{flatMap}(q,\sigma_C(c))
   =\operatorname{flatMap}(f,q(c)).
$$

A read between true raw tile boundaries similarly yields the
actual legal collar occurrence list and its stack trace by induction
on physical placements. Its raw expansion is exactly the original
read word.

#### E. Construct the interval certificate, not just its label assumptions

The degree-one tensor index has a unique empty suffix, so a rational
raw-length coordinate vector v embeds as the same three coordinates.
The tensor action in degree one is the actual incidence action, the
standard basis vector maps to the single raw generator, and the
linear coordinate equation on a physical edge path gives the
constant-one label equation by the square-zero top layer. Literal
path concatenation adds the coordinate vectors at degree one.

For the raw, whole-collar and stack path operators, use the exact
all-degree characteristic-polynomial separation. Start their
coherent truncated labels from these degree-one coordinates. Both
literal commuting morphisms pull back the unique compatible raw and
stack labels to the same whole-collar labels at every degree.

At a word pair u,v choose total degree max(|u|,|v|)+1. Choose actual
polynomial representatives of the finite quotient labels and obtain
the raw representative's linear term from its proved coherence down
to degree one. The two unique pullbacks and the quotient kernel
identity construct precisely the `edgeBinding` coefficients in the
existing `IntervalCertificate`; no polynomial labels or higher
residuals are extra premises. The two actual reads of the shared
stack interval have the same trace, by equality of the actual
physical flow and the trace uniqueness theorem. This produces the
literal shared path. The existing certificate's checked word
separation then gives u=v.

The final finite/hull interface still requires concrete physical
whole-tile paths and rational edge coordinates at the actual
raw-cut refinement. `C4ActualForwardBinding` shows the explicit
specialization to the actual chain projection, actual forward
graph bond traces, original BD presentation and previous
stationary injection; full source compilation and the witness
construction at that refinement remain separate checks.

### Evidence and replay

The verification report gives exact accepted endpoints with
standard-axiom receipts. The isolated proof replay uses the pinned
project source bodies of eight hull modules and four BD modules
in scoped sections; their intra-group imports are replaced by the
preceding actual source bodies. The prior Trace, Walk, PathMap and
IntervalCertificate definitions and finite theorems are extracted
verbatim, excluding later topology-dependent declarations. No
geometric claim is supplied as an axiom or stubbing declaration.
The prior ordered-word proofs and their already accepted pure
library objects are reused at their exact sources.

The grouped build is explicitly not a claim that every actual
project module compiled separately. It is a fresh kernel replay
of the named new proofs on those actual finite/hull declarations.
The logs include the previous failures (type inference, dependent
elimination and resource failure) separately from successful receipts.

```sh
archive/2026-12-07/c4-literal-interval-closure/replay-isolated.sh PINNED_PROJECT FRESH_OUTPUT
archive/2026-12-07/c4-literal-interval-closure/replay-full.sh PINNED_PROJECT FRESH_OUTPUT
```

The first reproduces a source-body replay after the previous 95
pure endpoint gate. The second retains the predecessor 47/395/63/116
gates, checks the new modules as individual modules against the full
project, and requires the actual graph specialization. It never takes
an isolated source-body success as a full topology receipt.

### Negative controls

- The prior one-step rectangle fails for a singleton with a mixed
  neighbor cochain. The new stationary singleton identity control
  shows that if expansion is absent no number of iterates kills
  that defect. The improvement is transience under actual positive
  length expansion, not a deletion of the negative case.
- Transient finite vertices/flaps may contribute zero roots; finite
  cycles need not contribute only 1. The finite graph annihilator
  retains both factors, including the stabilization exponent.
- Determinant +/-1 gives the earlier exact ordered tensor resonances;
  the final separation remains a nonunit irreducible cubic theorem.
- Counting equal edges does not identify a physical trace: midpoint
  injectivity and strict interior-not-vertex conditions are preserved.
  Repeated occurrences are kept, not deduplicated.
- An empty read is not a positive interval. The label certificate
  cutoff covers the empty word; the physical theorem explicitly
  requires positive endpoint separation and actual bounding tiles.

### Non-claims / remaining gaps

The concrete chain-quotient raw-cut refinement, uniform whole-tile
path choice and rational edge-vector representation still require
full actual-source binding and verification. The actual stationary
injection is the preceding verified mathematical input, not
constructed here by an abstract dimensional comparison. The
`C4ActualForwardBinding` specialization is a full-replay candidate.

General eigenphase detection, actual stable uniqueness and
periodic strict-carrier fork extraction, and the final Twin/ER
proof remain separate dynamical obligations. No universal C4,
coincidence-rank-one or PSC claim is promoted. The original operator
singleton result removes the particular power-transfer obligation
for the collar spectrum, not every possible future use of powers.
