# C4 priorities 3 and 4 — whole-tile collars, coherent labels, strict-carrier wall

**Boundary.** This is a continuation of the
[actual stack graph](../c4-stack-bonding/README.md) and
[all-degree spectral increment](../c4-stack-spectrum/README.md).
It is an archive, not a governed theorem promotion. See the local
verification record for the exact kernel-checked subset; the remaining
source-bound geometric files require the full replay. The
[stop/go note](../../../docs/c4-whole-collar-graded-paths-stop-go-2026-12-07.md)
records the change from a proper-return graph to a literal whole-tile
collar alphabet.

## Work shown

### 1. Scope and hypotheses

Let S be a primitive expanding recognizable ternary length substitution,
with irreducible incidence polynomial and |det M| > 1. Here M is the
rational matrix of literal letter-occurrence counts. Work at an actual
inflation power if necessary so that every image has length at least two.
The new collar theorem itself explicitly assumes this length condition.
For a primitive expanding substitution, the shortest image length tends
to infinity: primitivity ensures that every letter's sufficiently
iterated image contains each letter, and a further power containing a
growing image yields a uniform doubling bound. The powered incidence
matrix has the requisite nonunit norm and irreducible Pisot cubic
polynomial: the Perron power cannot be rational (its conjugates contract),
and its degree divides three. Binding the chosen power to the actual
hull, rank, recognition and periodic state spaces remains an explicit
source obligation; this is not silently delegated to an arbitrary power.

Let C be the finite set of actually occurring triples (b,a,c), where
the central raw tile a is the edge being traced. Its raw word is [a].
Take the actual chain-collar graph of the preceding archive, with
epsilon less than half the shortest tile length. The no-small-dense-shift
condition and the actual rank-two eigenphase-detection premise are
retained. No same-fibre disjoint pair is assumed to be in the
dense-eventual stack relation.

### 2. Direct collar spectrum

Define the full triple alphabet first, including illegal triples only
as an algebraic extension. A child word is obtained by decorating the
literal image of a with its true neighboring child letters, taking the
left external letter to be last(sigma b) and the right external letter
to be first(sigma c). Erasing the collars gives exactly sigma a, in
order, not just its Parikh vector.

For a cochain h on full triples, let D_h(l,w,r) be the sum of h over the
decorated word with outside letters l and r. When |w| >= 2,

$$
D_h(l,w,r) + D_h(l',w,r')
= D_h(l,w,r') + D_h(l',w,r).
$$

Indeed the first child depends only on the left neighbor, the last
only on the right neighbor, and every inner child is central. For
singleton images this fails: use Boolean letters and the cochain
h(b,a,c) = 1 when b=c and 0 otherwise. The four values are 1,1,0,0.
This negative control is kernel-checked.

Consequently the image of the full collar cochain operator is contained
in the image of a linear lift from central cochains and two seam
channels. This auxiliary space need not inject into collar cochains.
On its central channel the action is the literal incidence pullback;
on each seam channel it is pullback along the finite function

$$
(b,a) \longmapsto (\operatorname{last}(\sigma b),
                         \operatorname{first}(\sigma a)).
$$

The interior seams contribute sums to the central channel. By the
exact-sequence annihilator lemma and finite-function repetition, some
polynomial chi_M(X) X^m (X^k - 1), k>0, kills the auxiliary operator.
The full collar operator is therefore killed by that polynomial times X:
the extra X moves every vector into the image of the lift. Restriction
to any closed subset of the triple alphabet is an equivariant
surjection (extend a cochain by zero), so the same annihilator holds
on the closed language. The occurrence-count matrix is the transpose
of cochain pullback. Its only possible roots, over any field extension,
are incidence roots, zero, and roots of unity. No claim about exact
multiplicity or semisimplicity is made.

Compose with the previous nonunit field-norm separation for all ordered
tensor degrees d>=2. The collar characteristic polynomial is coprime
to the full tensor characteristic polynomial in each such degree.
The actual chain operator used by the existing graded-lift interface
counts literal children; the accompanying matrix bridge proves that
its characteristic polynomial is the occurrence polynomial.

### 3. Source-bound geometry and the literal path commutation

The actual refined graph is strengthened with the raw seam origins.
They belong to the same divided length module as the other exact cuts.
Close the old vertices, edge-midpoint representatives and raw seam
origins under forward inflation, insert all their marked preimages,
and preserve the original quotient relation. The candidate
`C4RawCutBinding` derives a common rational-length denominator for the
refined edges rather than assuming each edge is a raw letter.

For a legal triple (b,a,c), the actual quotient flow on the entire
closed central tile is the left seam chart, a central core chart, then
the right seam chart. It depends only on this triple, including at both
raw endpoints. The existing actual flow-path theorem supplies a
positive oriented trace of that full tile. A chosen trace for one
occurrence is transported to every occurrence by affine reparametrization
and equality of the physical quotient paths.

To complete the source-bound commutation proof:

1. For a triple realized at a cut x, inflate that entire occurrence.
   The central raw interval [beta*x,beta*(x+ell(a))] carries sigma(a).
   Its bounding neighbors are the last child of sigma(b) and the first
   child of sigma(c), because the left image ends at beta*x and the right
   image starts at the right endpoint. Induction on the literal child
   list gives an actual occurrence witness for each decorated triple.
   Thus C is closed under this exact child substitution. No occurrence
   chosen from an independent pair of legal seams is substituted.
2. Concatenate the child traces, at their actual shared raw cut vertices.
   Subdividing an original stack edge by its actual bondTrace, and
   scaling the physical parameter by beta, gives another trace of this
   same inflated interval. Concatenate along the original path.
3. The ordered trace is unique: the first edge must end at the same
   physical time in both traces, since an interior point is never a
   vertex; its midpoint identifies the edge; induct on the remaining
   path. Both constructions therefore have identical edge lists.
   This proves `(sigma_C c).flatMap Q = (Q c).flatMap stackInflation`.
   Raw erasure gives the other literal commutation
   `(sigma_C c).flatMap raw = sigma (middle c)`.

The code includes candidate proofs for raw-cut construction, trace
concatenation/uniqueness, occurrence-independence, rational degree one,
read-path assembly and equality of shared actual traces. The
actual legal-language closure and inflated trace comparison above
still require source-bound Lean binding; neither is treated as an
axiom that has already been proved.

### 4. Degree one is a coordinate identity, not just a length check

Every refined edge length is in a single rational length module.
Irreducibility of the length action implies that the three raw lengths
are rationally independent (the existing `length_independent`).
Thus each edge length has a unique rational vector of three
coordinates. The vector sum along a whole central tile equals the
corresponding standard basis vector: equality of scalar lengths
implies equality of rational coordinates by injectivity. Similarly
the vector sum on its literal inflated edge path is M times the
edge vector. This requires actual positive physical paths and grid
membership, not a Perron dimension or multiplicity claim.

### 5. The actual noncommutative graded construction

Use A = Q[FreeMonoid({0,1,2})], the algebra of finitely supported
rational coefficients on ordered words. Let I_{n+1} be the two-sided
ideal of terms of length >= n+1 and A_n = A / I_{n+1}, for total degree
at most n. Let pi : A_{n+1} -> A_n. The kernel is exactly the homogeneous
degree-(n+1) tuple, with one coordinate for every ordered word of that
length. The top injection is injective; the truncation is surjective,
and membership in its kernel gives a representative with zero lower
coefficients. This is a square-zero ideal (2(n+1) >= n+2).
Any constant-one label acts by the identity on the top ideal on both
sides. This is proved in the actual ordered-word quotient, not assumed
for an unspecified graded ring.

The source endomorphism is the unique Q-algebra map on free generators

$$
X_a \longmapsto \sum_b M_{ba} X_b.
$$

It preserves each degree ideal. Expand the image of an ordered monomial:
its coefficient at (i1,...,id) is the product of the d matrix entries
M_{i_j,a_j}. This is exactly the recursive full Kronecker tensor
matrix. The source map preserves the filtration, commutes with
truncation and has `tensorPower M d` as the action on the actual top
layer. No tensor-sector projection or commutative replacement is used.

Given the constant-one degree-n labels, choose any representatives at
degree n+1. For each edge the difference between the source action and
the product along its image path lies in the top kernel, because the
lower equations hold. The exact kernel theorem constructs the residual.
A top-degree correction C must satisfy the Sylvester equation

$$
T_{n+1} C - C B = R.
$$

Its left/right constant-one actions and square-zero property make the
path-product correction the sum of the corrections along the *literal*
image list. Coprimality and Cayley–Hamilton give the unique solution.
Every other upper choice differs by a top correction, so uniqueness
is uniqueness of the actual upper labels, not uniqueness only of one
chosen coordinate system. Recursion gives coherent finite truncations
from degree one. There is no analytic convergence or limit argument.

A genuine commuting path morphism pulls back a solution. If its
degree-one pullback matches the specified base, the unique next-degree
lift implies that this pullback equals the canonical label at every
degree. Apply this twice to the whole-tile collar graph: from raw
letters and from the actual stack graph. For total degree
N=max(|u|,|v|)>=1, choose representatives of the respective N-labels.
The representative of a raw letter has the form 1+k_a with
k_a=X_a modulo all degree>=2 terms, by coherence down to degree one.
The two pullbacks give the edgeBinding coefficient equalities through N.
Concatenating the whole-tile paths of a literal Reads interval gives
the left and right raw expansions exactly. StackRel gives equality
of the translated chainProject at every real position, so the two
actual traces coincide in order. This produces an actual
`IntervalCertificate u v`; the previous finite word-separation
theorem then gives u=v. The named interval assembly is conditional on
the graded label identities and actual occurrence paths, which are not
all bound together in the kernel in this increment.

### 6. Strict-carrier exclusion, then Twin and ER

The written rank-two program
[Theorems TT and NI](../../../docs/c4-rank-two-wall-2026-11-16.md)
reduces periodic top-track injectivity to a neutral characteristic
cofactor of the strict carrier. At the *algebraic* part of that
reduction there is a simpler exact proof in the nonunit case:

Let B be a finite rational carrier endomorphism, Q a nonzero
first-defect map into the full ordered tensor degree d>=2, and assume

$$
QB = T_d Q.
$$

If the characteristic roots of B are incidence roots, zero or finite
order, the nonunit norm theorem makes chi_B and chi_T coprime. By
Bézout and Cayley–Hamilton, evaluating chi_B on the tensor target is
injective. Intertwining gives chi_B(T_d) Q = Q chi_B(B) = 0, hence
Q=0, contradiction. Thus the support implication from injective
periodic tracks and a nonzero actual first defect cannot both hold.
Semisimplicity, a swap eigenspace and a restriction to degree 2 or 3
are not needed in this algebraic proof.

The actual reduction still needs (i) a periodic legal primitive
carrier subsystem at the correct powered substitution; (ii) TT's
neutral cofactor from periodic track injectivity; (iii) the literal
ordered first-defect intertwining, including nonzeroness; (iv)
extraction of distinct *actual* forward-stable hull companions from
periodic pair-space collisions. An abstract combinatorial pair
tiling and a same-fibre dense-eventual companion are not automatically
a forward-stable disjoint pair. The latter is the `StableRel` in
the previous twin construction. Distinct companions of the same
tiling, if actual, violate stable-partner uniqueness.

`C4StrictAssembly` makes the final conditional composition explicit:
actual interval certificates -> unique stable partners; strict-system
to actual stable-fork extraction -> no strict system; these -> Twin
through the previous actual shared-vertex argument. The actual
`EventualRange S` premise of Theorem R is preserved separately.
Neither H4 spectral containment nor construction of a Twin alone
supplies ER. No conclusion of Theorem R is asserted without both inputs.

## Evidence and gates

The pure algebra gate audits exact new source bodies (including the
concrete nonunit and singleton negative controls). For the isolated
local replay, the original algebra-only declarations of
`PeriodicPartnerStackWordRigidity` are copied verbatim, excluding its
one hull-fixed-tiling theorem and replacing its hull import with the
independent spectral algebra import; the full original
`PeriodicPartnerGradedLift` is compiled verbatim. This keeps the pure
test independent of the unavailable geometry build and does not
constitute a full PscVerif replay.

The separate full gate uses the actual project, invokes the preceding
47/395/63/116 receipt gates unchanged, and requires both the
spectral and geometric archives to compile, compare their exact source
bytes, and pass the existing fail-closed axiom audit. The verification
record states which gates were actually run. The pure gate is a
useful reproducible increment, not evidence of an unrun full gate.

| Module | Scope |
| --- | --- |
| C4CollaredSpectrum | Direct collar-spectrum bound and all-degree coprimality, singleton control. |
| C4WordOperators | Literal occurrence matrix = actual graded edge-chain matrix. |
| C4TruncatedTop | Ordered words, actual two-sided ideals, top kernel and square-zero laws. |
| C4TensorAction | Actual free-generator action and complete tensor coefficient formula. |
| C4LiftTower / C4WordLift | Exact lift existence/uniqueness, coherent tower and path pullback. |
| C4StrictDefectWall | Nonzero defect against incidence/peripheral carrier spectrum. |
| C4RawCutBinding / C4WholeTilePaths / C4IntervalAssembly | Source-bound geometric candidates; full project verification is still required. |
| C4StrictAssembly | Conditional actual Twin and ER composition; not a strict-carrier-exclusion theorem without its fork premise. |

Remaining obligations: general topological eigenphase detection; full
source-bound stack spectrum; actual legal closure, power transfer and
literal inflation-path commutation; final actual graded coefficient
and interval binding; TT/NI source binding and stable-fork extraction;
actual ER; unit and higher-rank cases. All are tracked separately.
The unit case has determinant resonances, which make this particular
all-degree norm argument inapplicable. There is no universal
C4, coincidence-rank-one or PSC closure claim.
