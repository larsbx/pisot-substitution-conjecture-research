# Source decision: literal rectangle origin from periodic hull geometry

Baseline: `ba108452ac5243fab864c19b259f17671d007c70` (merged #689).
Proposed target: the conditional #675 `RectangleOrigin S` for ternary length
substitutions with expanding positive lengths and irreducible nonunit
incidence, using the algebraic literal-padding theorem, not a new
criterion for coincidence rank.

| Primary source (checked 2026-12-05) | What transfers; what does not |
| --- | --- |
| [Barge–Diamond–Swanson, The branch locus for one-dimensional Pisot tiling spaces, §2](https://arxiv.org/pdf/0804.0930) | Simultaneous inflation periodicization of distinct asymptotic tilings and examples of special asymptotic tilings. Periodicity alone is not an origin-vertex criterion. Here periodicity and exact directional agreement are already explicit inputs. No recentering of the four independent cells is allowed. |
| [Barge, Factors of Pisot tiling spaces and the coincidence rank conjecture, Lemma 13 and Example 16](https://arxiv.org/pdf/1301.7094) | Unique disjoint regional-proximal partner under rank two and trivial stack relation; the period-doubling factor admits a bi-asymptotic pair. Neither the published twin assertion nor mod-2 parity alone supplies the repository's stronger vertex-disjointness and exact asymptotic-preservation fields. Keep `Twin` as a named input. |
| [Barge–Diamond, Cohomology in one-dimensional substitution tiling spaces, Corollary 3 and Theorem 4](https://arxiv.org/pdf/math/0702669) | Eventual-range asymptotic cycles in the cohomology formula. Identification of the model with the actual hull remains H4; `EventualRange` is not constructed by this work. |

Closest construction in the repository: #675's archived rectangle route
(`RectangleCandidate.lean`) and the governed
[`PeriodicPartnerEvenTails`](../proof/PscVerif/PscVerif/PeriodicPartnerEvenTails.lean)
placed-word lemmas. #689's
[literal padding](../archive/2026-12-02/padded-obstruction/padded-rectangle.md)
supplies the factorization under hypotheses on the **original** incidence,
not on an assumed irreducible power.

**Decision: proceed, narrowly.** Derive a common positive power, select
actual vertices of the common exterior rays at negative/positive coordinates,
extract literal words and common pads, and prove that a factorization puts
a vertex and the two exact agreements at a single cut. The already stated
separator expansion forces this cut to the original zero. Reuse the
branch-normalized impossibility for extracted words and compose the origin
contract with the complete-square twin endpoint. No mod-two nilpotence,
irreducibility of powered incidence, realization theorem, or new
cohomology claim is needed.

Controls to retain: a zero period or a merely approximate vertex is not a
witness; a row pad is shared by its row, not by its column; a cut inside a
tile is not a vertex; open-ray agreement is about whole labelled placed
tiles (including tiles reaching across a threshold). The reducible
length-3 morphism `0→202, 1→212, 2→222` with lengths 2 supports
inflation-fixed centered defect tilings with all tails equal away from the
central tile; the checkerboard of the two defects is branched and has no
origin vertex. Its determinant is 3 but its characteristic polynomial is
reducible. This is a control for the spectral premise, not a Pisot/Twin
counterexample. Empty factors and distinct left/right cell boundaries must
also be handled. No novelty or independent review is claimed.
