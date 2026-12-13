# Cohomological nonconjugacy of the literal determinant-two family

**Result (written corollary and end-to-end native Lean candidate).** For every integer $k\ge 1$, let
$\sigma_k=(1,01^k2,001)$ on the alphabet $\{0,1,2\}$, let $\beta_k$ be its
Perron root, and let $\tau_{\beta_k}$ be the standard substitution defined by
the *greedy* expansion of $1$ in base $\beta_k$. Their Perron-length tiling
spaces are not homeomorphic. In particular their two-sided symbolic shifts
are not topologically conjugate. This is a structural distinction, not
another proof of pure discrete spectrum.

## Work shown

### Assumptions and hypotheses

The source comparison in [the November 14 review](c4-parameter-family-stop-go-2026-11-14.md#prior-coverage-and-conjugacy-screen)
ruled out one-step intertwiners but did not rule out conjugacies of dynamical
systems. The accepted positive-parameter family [#706](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/706)
concerns the literal shift's invariant probability and spectrum; it does not
identify it with a beta-shift. The [post-stationary obligations](psc-post-stationary-obligations-2026-12-12.md)
now place independent cohomological structure under P2.2, distinct from
external stationary spectral closure and its native correspondences.

The imported theorem is M. Barge and B. Diamond, *Cohomology in
one-dimensional substitution tiling spaces*, Proc. Amer. Math. Soc. 136
(2008), [Theorem 4, arXiv:math/0702669](https://arxiv.org/pdf/math/0702669),
[doi:10.1090/S0002-9939-08-09225-3](https://doi.org/10.1090/S0002-9939-08-09225-3).
It applies to primitive aperiodic substitutions. In its notation the flap
eventual range has $c$ connected components and cycle rank $b$; the degree-one
Čech cohomology is the direct limit of the incidence transpose, modulo a
free subgroup of rank $c-1$, with an additional free summand of rank $b$.
In particular for a nonsingular $d$-letter incidence and connected eventual
range its rational dimension is $d+b$. We verify all these hypotheses below.

### Derivation / reduction

**1. Identify the comparator, including the exceptional parameter.**
The source-column incidence of $\sigma_k$ is

\[
 M_k=\begin{pmatrix}0&1&2\\1&k&1\\0&1&0\end{pmatrix},\qquad
 p_k(X)=X^3-kX^2-2X-2,\qquad \det M_k=2.
\]

The positive root is unique: for $X>0$ its equation is
$X-k=2/X+2/X^2$, where the two sides are respectively strictly increasing
and strictly decreasing. For $k\ge2$, $p_k(k)<0<p_k(k+1)=k^2-3$ gives
$k<\beta_k<k+1$ and $\beta_k>2$. In the greedy remainder recurrence
$r_0=1$, $d_i=\lfloor\beta_k r_{i-1}\rfloor$, $r_i=\beta_k r_{i-1}-d_i$,
the products are $\beta_k$, $2+2/\beta_k$, and $2$. The digits are therefore
$(k,2,2)$ and the standard simple-Parry substitution is

\[
 \tau_{\beta_k}=(0^k1,002,00) \qquad (k\ge2).
\]

For $k=1$, $p_1(9/4)=-11/64$ and $p_1(23/10)=277/1000$, hence
$9/4<\beta_1<23/10$. Writing $\beta=\beta_1$, the exact greedy recurrence is

| Step | Digit | Remainder |
| --- | ---: | --- |
| 1 | 2 | $\beta-2$ |
| 2 | 0 | $\beta^2-2\beta$ |
| 3 | 1 | $-\beta^2+2\beta+1$ |
| 4 | 0 | $\beta^2-\beta-2=2/\beta$ |
| 5 | 2 | $0$ |

The first remainder is between $1/4$ and $3/10$; the second is between
$9/16$ and $69/100$; the third is one minus the second; the fourth is
$2/\beta\in(0,1)$. Thus each named digit is the actual floor and no earlier
remainder vanishes. The greedy expansion is $20102$, so

\[
 \tau_{\beta_1}=(001,2,03,4,00)
\]

on **five** letters. The tempting three-letter same-cubic companion
$(01,002,00)$ is not the greedy beta-substitution for this exceptional
parameter. It can be compared as an ordered substitution in its own right,
but cannot replace the greedy comparator.

For $k\ge2$ the comparator is a companion incidence with characteristic
polynomial $p_k$. At $k=1$ it has characteristic polynomial

\[
 X^5-2X^4-X^2-2=p_1(X)(X^2-X+1).
\]

Both are nonsingular (determinant $2$). All substitutions above are
primitive: the literal incidence graph is strongly connected with a
self-loop at $1$; the greedy comparators contain a successor cycle through
all letters and a self-loop at $0$. The Perron root in each case is the
positive root $\beta_k$. The monic cubic $p_k$ has no rational root: its
only candidates $\pm1,\pm2$ all give nonzero evaluations for $k\ge1$. In
particular $\beta_k$ is irrational. For a primitive substitution a periodic
shift would have a rational letter-frequency vector $v$, and the primitive
PF-frequency identity $Mv=\beta_k v$ would then force $\beta_k$ rational.
Hence the shifts are aperiodic. This verifies both Barge–Diamond hypotheses,
including the reducible characteristic polynomial of the five-letter
comparator; that theorem does not require irreducibility or Pisot contraction.

**2. Compute the actual eventual range, without a finite complexity cap.**
An allowed adjacency $ab$ is a flap from the terminal endpoint of $a$ to the
initial endpoint of $b$. The endpoints of the same letter on opposite sides
are distinct vertices. Let $F,L$ be the first- and last-letter maps and
$B(ab)=L(a)F(b)$ the flap map. Allowed flaps are closed under $B$; their
stable image is exactly the set of periodic allowed flaps.

For the literal substitution $F=(1,0,0)$ and $L=(1,2,1)$ at every positive
parameter. The image of *any* flap lies in $E=\{10,11,20,21\}$. The internal
flaps $00,01$ of $\sigma_k(2)=001$ are legal. Their images under $B$ are
$11,10$, whose images are $20,21$. The map then interchanges $11$ with
$20$ and $10$ with $21$. Hence $E$ is the exact eventual range. Its two
terminal and two initial vertices give the complete bipartite square
$K_{2,2}$, with one component and cycle rank one. This witness applies at
$k=1$ without assuming an internal repeated $1$ in $\sigma_k(1)$.

For $k\ge2$ the greedy substitution has $F=(0,0,0)$ and
$L=(1,2,0)$, a full cycle. Its legal flap $00$ and its successive images
supply every flap in $\{00,10,20\}$, and every flap image has that form.
This is the connected star $K_{3,1}$. At $k=1$, for the actual five-letter
comparator $F=(0,2,0,4,0)$ and $L=(1,2,3,4,0)$; $F^2$ is constant zero.
The legal flap $00$ again supplies the entire last-letter cycle,
$\{00,10,20,30,40\}$. This is the connected star $K_{5,1}$. Both stars are
trees. No unattached endpoint is counted as a vertex in these graphs.

**3. Apply the cohomological invariant.** Since the incidence matrices are
nonsingular, their rational stationary direct limits have dimension equal
to the alphabet size. The component correction is zero in every case. Thus
Barge–Diamond Theorem 4 gives

| Family | Letters | Eventual edges | Incident vertices | $c$ | $b$ | $\dim_{\mathbb Q}\check H^1$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $\sigma_k$, $k\ge1$ | 3 | 4 | 4 | 1 | 1 | 4 |
| $\tau_{\beta_1}$ | 5 | 5 | 6 | 1 | 0 | 5 |
| $\tau_{\beta_k}$, $k\ge2$ | 3 | 3 | 4 | 1 | 0 | 3 |

A homeomorphism induces an isomorphism on Čech cohomology, contrary to these
dimensions. The positive PF-length suspension of a symbolic substitution
hull is homeomorphic to its unit-roof suspension by rescaling each tile
interval linearly by its roof length, compatibly with end identification.
A symbolic shift conjugacy induces a homeomorphism of unit-roof suspensions
via $[x,t]\mapsto[h(x),t]$. Composing these maps would give a homeomorphism
of the Perron-length tiling spaces, which has just been excluded.

The written rank calculation also excludes homeomorphism of *any* literal family member's
tiling space with *any* greedy member's tiling space, even at different
parameters. This conclusion concerns the spaces, not just a chosen
inflation-equivariant conjugacy; it does not exclude every form of measurable
or Cantor-base orbit equivalence.

### Native formal closure

The candidate closes the earlier recognition and suspension obligations without
assuming a literature theorem as an axiom. Its final endpoint is
`Psc.C4FamilyNonconjugacyFinal.every_positive_parameter_no_shift_conjugacy`.
It quantifies over the actual two-sided legal symbolic hulls, with only the
integer parameter and the hypothesis $1\le k$. The stronger actual ordinary
hull nonhomeomorphism is `every_positive_parameter`. Both use concrete
positive length geometries at the root constructed from the literal incidence;
the root is not supplied by a caller. The exceptional branch has the literal
alphabet `Fin 3` and the genuine comparator alphabet `Fin 5`.

The verification chain is constructive at the literal-word level:

1. `C4ParameterFamilyGreedy` computes the exact Rényi digits, first zero
   remainder and zero tail, and identifies the simple-Parry ordered images.
   `C4FamilyNonconjugacyRoot` constructs and proves uniqueness of the expanding
   root from the original incidence polynomial.
2. `C4FamilyComparatorGeometry` builds positive Perron-length substitutions
   and proves common placed-primitive levels 2, 3 and 6, respectively.
3. `C4FamilyLiteralRecognition` reuses the existing literal parent-recovery
   proof at the same root. For the comparators, a nonzero terminal child marker
   identifies the parent label and its exact start. The final parent type has
   no such marker, but cannot be adjacent to another final type: the three-
   letter language excludes `22`; the five-letter language excludes `33`,
   hence `44`. The all-iterate `List.IsChain` argument is transported to actual
   legal placed hulls. `C4FamilyComparatorRecognition` proves injective
   inflation; `H4PrimitiveOnto` supplies surjectivity by actual recurrence
   and closedness. No recognizability premise remains.
4. `C4FamilyNonconjugacyER` identifies the actual finite Barge–Diamond model
   ranks (4, 3, 5), proving incidence injectivity and graph connectivity rather
   than assuming either. The archived `H4Closure.h4` identifies these model
   groups with rational Cech cohomology of the ordinary legal hull.
   `H4CechHomeomorphism` proves natural homeomorphism invariance and uses the
   rank difference to exclude a homeomorphism.
5. `C4GenericSymbolicLanguage` identifies every actual legal two-sided word
   with the itinerary of a tile-start transversal, including topology and
   next-tile/shift intertwining. `UnitSuspension` constructs the exact closed
   unit-band endpoint quotient. `C4GenericHullSuspension` maps it homeomorphically
   to the actual positive-length tiling hull by roof rescaling; the compact
   quotient and ordinary hull topology, not an exact-agreement proxy, are used.
   `C4GenericSymbolicSuspension` transfers any symbolic topological conjugacy
   to a forbidden ordinary hull homeomorphism.

### Evidence and replay

See the [candidate archive](../archive/2026-12-12/c4-family-nonconjugacy/README.md)
for the exact native Lean sources, endpoint audits, fresh source replay and
independent finite graph and marker-recovery controls. The uniform proof is
not a proof by finite testing. In particular the exceptional greedy digits
are independently isolated with integer polynomial reduction and rational
interval arithmetic, not a floating-point floor. The second, collared
Anderson–Putnam oracle independently agrees with both ranks at five
parameter values. The full fresh source replay passed: 94 modules (21 new
candidate modules), 14 audit scripts and 114 distinct recursive standard-only
axiom receipts. All reached project and H4 archive sources were rebuilt.
The dependency boundary is the manifest-pinned external package object cache.

### Negative controls

The literal proof at $k=1$ uses only $00,01$ in the fixed word $001$ and the
flap map; it cannot illicitly use an internal $11$ in $01^k2$. The same-cubic
three-letter companion at $k=1$ is rejected as a greedy comparator. Omitting
an eventual edge, adding a transient or illegal flap, identifying initial
and terminal vertices, adding a spurious isolated vertex, or changing the
incidence rank invalidates the certificate. Empty and nonpositive-parameter
inputs are also rejected by the independent oracle.

### Non-claims / remaining acceptance

The written proof uses a published cohomology theorem. The native candidate
instead builds the actual finite model, recognition, H4 comparison and
symbolic suspension from repository sources. Its final theorem has no
caller-supplied root, rank, primitivity, recognition or suspension premise.
Local kernel verification and archived source replay are recorded separately
from hosted CI and canonical proof-bank registration. The five-letter
comparator has reducible characteristic polynomial and is not an instance of
the irreducible-incidence stationary spectral import. These are independent
structural nonconjugacy results, not a new spectral theorem or a general PSC
closure. No new independent human-review receipt is claimed. Neither a
measurable-isomorphism obstruction nor a classification of all alternative
substitution presentations is inferred.
