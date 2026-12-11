# C4 priority 2 — actual stack edge spectrum and nonunit tensor exclusion

**Status:** a written deduction at the explicit actual-stack-binding
hypotheses, with an isolated Lean candidate and a fail-closed replay gate.
See the accompanying verification record for the precise locally compiled
subset. This is not a promotion of any C4 or PSC claim.

This continues the December 7
[actual stack-bonding archive](../c4-stack-bonding/README.md), building on the
[November 21 graph-spectrum review](../../../docs/c4-graph-spectrum-review-2026-11-21.md)
and the [November 20 word-rigidity proof](../../../docs/c4-nonunit-stack-word-rigidity-2026-11-20.md).
The targeted source decision is
[recorded here](../../../docs/c4-actual-stack-spectrum-stop-go-2026-12-07.md).

## Work shown

### Assumptions and hypotheses

Let `S` be the actual primitive expanding ternary length substitution with
the explicit recognizable-inflation, PisotData and no-small-dense-shift inputs
from the existing `ActualStackBinding`. Its construction at rank two uses the
separate `EigenphaseDetectsRP` premise. Let (M) be `incidenceQ S` (column
counts of the literal letter images), and let (B) be the edge-chain
operator of the actual forward-invariant subdivision `A.graph`. The latter
takes each basis edge to the sum of the occurrences in its actual oriented
inflation path. The predecessor's `edge_matrix_transpose` relates it to the
finite graph's pullback on edge cochains.

The dynamical transfer is conditional on the actual equivariant injection
`A.toBD`, with `A.toBD_injective` and `A.toBD_equivariant`. We do not obtain
it from dimension matching, an abstract embedding of graphs, or equality of
ranks.

For the final all-degree statement we additionally impose
(\chi_M) irreducible over Q and (|\det M|>1). These are precisely the
nonunit incidence hypotheses; the spectral containment before this last
step does not require them. An application to an inflation power must carry
the same hypotheses for that actual powered matrix. In the irreducible
Pisot cubic regime they persist: a positive power of the Perron root has
degree three since its other conjugates have modulus below one, so it is
not rational; its determinant is a positive power of the original norm
in absolute value.

### Derivation / reduction

#### 1. The exact-sequence annihilator lemma

For equivariant linear maps (U\xrightarrow f V\xrightarrow g W)
with `range f = ker g`, let (A,C,D) be the three actions. If
(p(A)=0) and (q(D)=0), then ((pq)(C)=0).
Indeed (gq(C)=q(D)g=0) puts every (q(C)v) in the image of (f).
Applying (p(C)) gives (f p(A)u=0). This requires neither a split
exact sequence nor an invariant choice of complements. Polynomial
annihilators also descend along equivariant surjections and restrict along
equivariant injections.

For any function (f) on a finite set, two powers (f^m,f^{m+k}) agree
with (k>0). Pulling back functions gives (F^{m+k}=F^m). Therefore
(F) is killed by (r_{m,k}(X)=X^m(X^k-1)). Every root of this
polynomial over every extension field is zero or of finite order.

#### 2. The original Barge–Diamond model

In the **actual** BD complex, the tile-extension map embeds tile
cochains (zero on the flap edges). Restriction to the legal flaps has
precisely this kernel. The two equivariance identities are the existing
`bdMap₁_tileExt` and `flapRes_bdMap₁`. On the tile block the action is
`incT (ofSubst S)`, whose matrix is (M^{\mathsf T}); the incidence
identification is an equality of occurrence counts in the literal words.
On the flap quotient the action is pullback along
(ba\mapsto \operatorname{last}(\sigma b)\,\operatorname{first}(\sigma a)).
This is a function on the legal flap set, not a graph selected to have
the right spectrum.

Cayley–Hamilton and Step 1 therefore give, for some (n\ge0, l>0),

$$
p(X)=\chi_M(X)X^n(X^l-1),\qquad p(\mathrm{bdMap}_1)=0.
$$

The quotient to finite-stage (H^1) and then the stationary limit carry
this annihilator, by surjectivity at the first step and the union of
the stage images at the second. This argument does not need the
eventual-range dimension formula or identify the *full finite* edge
spectrum with the hull spectrum.

#### 3. Actual stack cochain action and the lost transient terms

Let (H) be the finite actual stack (H^1) operator. By the
inflation-equivariant injection of its stationary limit in the actual
ordinary BD limit, the limit shift is annihilated by (p). For
finite-dimensional (H^1), the stationary limit is its stable image,
via `limEquiv` of `BargeDiamondModel`. Its stage-zero map kills
precisely the vectors killed by a sufficiently high common power
(H^N). In particular (p(H)v) maps to zero in the limit; hence
(H^Np(H)=0) for all (v), using the same stabilization index (N).

Write (C) for the actual finite stack *edge cochain* operator and
(V) for pullback along the actual graph vertex map. The path proof
`PathMap.coboundary` gives (C\delta=\delta V). The map to finite
(H^1) has kernel `range δ` exactly. On vertex cochains there are
(m\ge0,k>0) with (V^m(V^k-I)=0). Apply Step 1 once more:

$$
P(X)=X^m(X^k-1)\,X^N\,\chi_M(X)X^n(X^l-1),
\quad P(C)=0.
$$

Thus the possible roots of (C), and by transpose those of (B), are
incidence roots, zero and roots of unity. This is an upper bound on
root support, **not** an equality of characteristic polynomials and
not a claim of exact multiplicities. It accounts for both transient
and peripheral contributions from the finite vertex/seam functions and
the nilpotent part lost in the stationary limit.

A rational annihilator gives the same root bound after arbitrary field
extension: extend the matrix and its polynomial identity, take a
nonzero eigenvector for a characteristic root, and evaluate the
annihilator on that eigenvector.

#### 4. Exact nonunit norm, all tensor degrees

Let (L) be a finite splitting field of the actual cubic polynomial
(\chi_M) over Q. Irreducibility in characteristic zero makes its roots
(x_0,x_1,x_2) distinct. For each (x_i) the minimal polynomial over Q
is (\chi_M), and ( [\mathbb Q(x_i):\mathbb Q]=3 ).
The tower identity gives the same positive integer

$$
r=[L:\mathbb Q]/3=[L:\mathbb Q(x_i)]
$$

for every root. The norm of a root down to Q is therefore
((\det M)^r), by the product-of-roots formula. Put
(D=|\det M|^r>1). The **absolute algebraic field norm**
(\nu(z)=|N_{L/\mathbb Q}(z)|) is multiplicative, and it sends
every incidence root to (D), zero to zero, and every root of unity
to one. This is not the complex or Euclidean absolute value.

The full ordered degree-(d) tensor power is the recursive Kronecker
matrix (M^{\otimes d}) with one index per tensor position. Conjugating
the base to its diagonal of the three roots and taking tensor powers
gives a conjugate diagonal with entries
(x_{i_1}\cdots x_{i_d}). Every such entry has absolute field norm
(D^d). For (d\ge2), (D^d>D>1), so no such entry can be an
incidence, zero or peripheral root. All eigenvalues of the tensor power
lie in (L); it is not necessary to assume that the edge polynomial
splits there.

In particular the two *rational* characteristic polynomials are coprime.
If they had a nonconstant common factor, it too would split in (L),
since it divides the split tensor polynomial; one of its roots would
contradict the norm separation. This proves the all-degree conclusion
without a numerical root search or a bounded truncation.

#### 5. Binding to the Sylvester interface

Let (T_d=M^{\otimes d}) act on the full ordered tensor coordinates.
Bézout for the coprime polynomials (\chi_B,\chi_{T_d}) and
Cayley–Hamilton for (T_d) imply (\chi_B(T_d)) is invertible.
Cayley–Hamilton for (B) gives (\chi_B(B)=0). These are exactly the
annihilator and target-injectivity arguments in
`PeriodicPartnerStackWordRigidity.sylvester_exists_unique`.

For every residual (R) there is thus a unique rational linear map
(C) with (T_d C-C B=R), at the source-bound stack scope and every
degree (d\ge2). The raw-letter case follows immediately by taking
(B=M). This supplies the missing *spectral* input to the next
graded-lift theorem; it does not construct the compatible actual
raw/stack labels.

### Evidence and replay

| Candidate module | Scope |
| --- | --- |
| `C4SpectralAlgebra.lean` | Equivariant annihilator transfer, exactness, finite-function repetition, peripheral roots. |
| `C4SpectrumCore.lean` | Literal BD tile/flap annihilator and quotient. |
| `C4ActualStackSpectrum.lean` | Stationary-limit transfer, finite-stage nilpotent repair, incidence matrix equality and actual edge-root support. |
| `C4TensorSpectrum.lean` | Arbitrary tensor degree, multiplicative field norm, splitting field, tensor polynomial and rational coprimality. |
| `C4StackSpectralExclusion.lean` | Actual stack/raw coprimality and uniqueness of the graded Sylvester correction. |
| `C4SpectrumControls.lean` | Transient and periodic terms; explicit unit resonance words. |
| `AuditC4StackSpectralExclusion.lean` | All named endpoints must pass the existing fail-closed axiom audit. |

The isolated full replay invokes the unchanged earlier stack, twin,
H4-topology and H4-edge-sums replays, keeps all 47/395/116/63 receipt
requirements, compares exact source bytes, compiles the new units, and
audits every named endpoint:

```sh
archive/2026-12-07/c4-stack-spectrum/replay.sh PINNED_PSCVERIF_PROJECT FRESH_OUTPUT_DIRECTORY
```

Use Lean 4.34.0-rc2 and Mathlib
`4edb0dbaa3b3cf729d86d1e2f035474d5ae2ac09`, as in the existing
manifest. Nothing changes the governed proof-bank, source pins, or
existing accepted files. A new executable census is not introduced;
the work is deductive Lean plus algebraic controls.

### Negative controls

- A constant map on two vertices has a transient kernel. Its pullback is
  not killed by (X-1); removing zero from the finite spectrum is wrong.
- A flip of two vertices has eigenvalues (1,-1). The peripheral term is
  not restricted to eigenvalue one at an arbitrary power.
- Example from the existing graph review: circle doubling has one-edge
  polynomial (X-2), but adding cuts (0,1/3,2/3) yields
  ((X-2)(X-1)(X+1)) on edges. The cycles still have (X-2).
  The new transfer retains the added vertex factors.
- If the base determinant is (+1), the ordered tensor index
  (i,0,1,2) has weight (x_i); with determinant (-1),
  the ordered index (i,0,1,2,0,1,2) does likewise. These are actual
  degree-four and degree-seven collisions, not failed numerical
  separation. The nonunit hypothesis cannot be removed.
- Reducibility cannot be deleted: roots of different minimal polynomials
  need not have the same field norm. Complex modulus is not a substitute
  for the common algebraic norm.

### Non-claims / remaining gaps

Explicit recognition, primitivity, expansion, PisotData and the actual
stack binding are preserved. Coincidence-rank-two construction retains
the eigenphase-detection premise unless its separate formalization has
been supplied. We have not asserted Perron multiplicity/length-label
uniqueness for the stack edges from a root-support-only statement.

The next obligations are the actual raw/stack degree-one and path-labelled
graded system, finite-truncation compatibility, strict-carrier exclusion,
and the unit and higher-rank cases. No universal C4, C1, BH, G1,
concentration, seed productivity, or PSC claim is promoted. The complete
Lean-replay acceptance of this archive is a separate gate from the
written deduction.
