# H4: source decision for the ordinary hull–cohomology comparison

Starting base: `ee096d1dc5621d94254790148fea129173d55afe` (merged #692).
Reconciled main: `6727b0e8d132e03b316cdc3e245089e41f90c7b5` (merged #691
then #694); the intervening tree-phase and collar-path archives change none
of the governed H4 proof dependencies. The [interoperability and replay
repair](../archive/2026-12-05/h4-topology/README.md) reconciles the two collar
carriers without changing the actual geometric inflation map.
H4 is the identification of the rational model `BDH1 (ofSubst S)` with
degree-one Čech cohomology of `LocalHull S`, compatible with inflation. It is
not the exclusion of the nonunit rectangle, the rank-two twin theorem, or
the Pisot substitution conjecture. #692 does not discharge H4.

## Primary sources and hypothesis transfer

| Source | Decision for this work |
| --- | --- |
| [Barge–Diamond, *Cohomology in one-dimensional substitution tiling spaces*, §3, Lemma 2, Corollary 3, Theorem 4](https://arxiv.org/pdf/math/0702669) | Use the two kinds of intervals, the actual inflation-induced bonding map, and its cellular homotopic replacement on cohomology. Their hypotheses include primitive aperiodic substitution and hence recognizable inflation. The geometric map and the cellular map need not have homeomorphic inverse limits. |
| [Anderson–Putnam, *Topological invariants for substitution tilings and their associated C*-algebras*](https://doi.org/10.1017/S0143385798100457) | Inverse-limit presentation is the established mechanism, not an original PSC theorem. An uncollared wedge of tiles cannot be substituted for a border-determining approximant. |
| [Barge–Diamond–Hunton–Sadun, *Cohomology of substitution tiling spaces*, §3, Theorems 1–2 and Corollary 3, §4 Theorem 4](https://arxiv.org/pdf/0811.2507) | An approximant remembers all tiles meeting a positive collar. With recognition, compatible inverse histories recover arbitrarily large patches. Čech cohomology commutes with the inverse limit; homotopy changes the cohomology map without authorizing a change of the underlying inverse-limit space. |
| [Solomyak, *Nonperiodicity implies unique composition for self-similar translationally finite tilings*, Theorems 1.1–1.2](https://doi.org/10.1007/PL00009386) | The marked interval tilings have finite local complexity and a scalar expansive substitution. Primitivity gives a single local-isomorphism class; aperiodicity gives unique composition. For a periodic fixed tiling of the substitution under inflation, pass to a positive inflation power as in Lemma 2.1 and then use injectivity of that power to deduce injectivity of the original map. General recognizability remains a written published import, not a new Lean theorem. |

The actual Lean carriers use half-open tile supports and an **open** collar;
the closed-support convention in the literature yields exactly the same
finite-patch relation away from collar endpoints. At the endpoints the
open-collar convention drops a neighbour touching only the boundary, so the
vertex identifications must be checked, not taken from a closed-ball patch
definition. `LocalHull` uses the small-translation topology; the exact metric
on `Hull` is not the topology of the cited tiling space.

## Decision

Proceed with the known theorem, not a novelty claim. Prove the source bindings
and topology in the actual carriers; use finite rational nerve cochains to
make the Čech transfer explicit. Distinguish a complete written application
of the cited comparison from a kernel-checked implementation of all its
steps. A named `H4`/cohomology-equivalence input is not a proof of H4.

Preserve the primitive/nonempty, expanding and recognizable assumptions in
the geometric comparison (recognition is already an explicit input to
`inflateHomeomorph`). Nonsingular incidence and connected eventual range are
only needed for the subsequent H3 dimension specialization. Neither Twin nor
coincidence rank enters the identification.

Negative controls: one-letter doubling is expansive and primitive but is
not injective on the ordinary hull; a flap-closed *superset* of the Fibonacci
two-letter language (including the forbidden `11`) is not the actual graph;
homotopic identity/constant maps of an interval have different inverse-limit
spaces; distinct refinement choices of a nerve can move a cocycle by an exact
coboundary, not necessarily leave the cochain unchanged. These controls must
not be replaced by a finite census claiming to prove a topological statement.


## December 6 implementation result

The approved source-binding route is now complete in pinned local Lean
at the explicit recognizable scope. See [the H4 closure archive](../archive/2026-12-05/h4-edge-sums/README.md)
for all actual-geometry and path-sum constructions, the final equivariant
endpoints, source-bound receipt audit and remaining hosted acceptance gate.
There is no change to the literature decision or the hypothesis boundary.
