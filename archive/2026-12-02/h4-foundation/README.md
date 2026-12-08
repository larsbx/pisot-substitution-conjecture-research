# H4 feasibility and first foundation increment

Status: archived Lean candidates for fresh CI replay, not proof-bank promotion.
Base: d8caab47856dce6717fbfe1f89801de90345d737 (after #677 and #679).
See the [November 30 foundations note](../../../docs/c4-rank-two-research-path-and-foundations-2026-11-30.md), §10, and the [Barge–Diamond paper](https://arxiv.org/abs/math/0702669).
No H4, C4, rank-two residue or universal PSC closure claim.

## Assumptions and hypotheses

The presentation uses finite alphabet, nonempty image words and the positive
length eigenvector of the existing LengthSubst. Collar separation additionally
requires positive collar radius, beta > 1 and compatible inverse histories.
The written realization argument uses a finite nonempty alphabet, a nonempty
primitive legal hull and bijective inflation. Use LocalHull (ordinary topology),
not Hull's exact-agreement metric, for topological comparisons. General
recognizability, connectedness and incidence nonsingularity remain independent
hypotheses unless established elsewhere.

## Derivation / reduction

**Presentation.** Consecutive letters in a placed image occur at a common cut
in a level-one supertile. A legal seam at x inflates to the last/first child seam
at beta*x in the next supertile by the eigenvector identity. Thus Data's language
can be the actual legalSeams S, not an arbitrary flap-closed superset. The
presentation does not require primitivity or recognizability. Primitivity would
also give graph connectivity from a substituted word containing every letter;
the path proof remains to be formalized.

**Geometric approximant.** Set m=min_a ell(a), epsilon=m/(4 beta),
delta=beta epsilon. Glue tile intervals [epsilon,ell(a)-epsilon] and seam
intervals [-epsilon,epsilon] by bdSrc/bdTgt. The finite endpoint relation is
closed, giving a compact Hausdorff graph. Map a tiling to the position of the
origin in the tile or pair meeting the open collar (-epsilon,epsilon).
At either collar boundary the graph gluing agrees with the single-tile
description. Prove exact collar fibers and continuity in the ordinary local
topology. Primitivity realizes each legal supertile patch in a hull tiling;
translation gives each position in an interval. These topological statements
are written obligations, not Lean results in this candidate.

**Inverse histories.** With Phi the inflation homeomorphism, define
J(T)_n=p(Phi^(-n) T). AgreeOn.inflate implies that p Phi descends to a continuous
surjective bonding map F, once p is a continuous surjection with the exact
collar fibers. Semiconjugacy makes J compatible. Equal histories imply exact
agreement on expanding collars (-beta^n epsilon,beta^n epsilon) and hence
equality of tilings. For any compatible sequence, the closed nonempty sets
{T | p(Phi^(-n) T)=x_n} are nested; compactness gives surjectivity. A continuous
bijection from compact to Hausdorff is a homeomorphism. The shift is
(F x_0,x_0,x_1,...) and J Phi equals shift J. Only the set-level coordinates,
shift and separation are candidates here.

**Geometric vs cellular map.** On every tile interval let h collapse its
two end pieces of width delta-epsilon and rescale its middle affinely onto
the tile interval. On seams h is identity. Interpolate with identity, keeping
all endpoints fixed. Then G=h F traverses each constituent tile and interior
seam once for each image word and the endpoint seam once for a seam input;
constant pauses do not affect the path sum. This yields the intended bdMap_0,
bdMap_1 comparison after proving the cellular comparison and homotopy
invariance. Keep the inverse limit of F, not G.

**Degree-one Cech comparison.** Construct finite open covers, rational H1 of
their nerves, refinement maps independent of refinement choices by contiguity,
and the direct limit. A finite subcover of product cylinders in the inverse
limit can be pulled back from a common sufficiently high stage. Surjectivity
of the stage projections identifies nerves of stage covers and their
pullbacks; this provides the cofinality argument for continuity. For the graph,
sufficient subdivisions and open stars give cofinal covers (handle loops and
parallel edges by subdivision). Prove subdivision chain equivalence and
naturality for G, and homotopy invariance for F and G. Compose with the
existing BDH1 direct limit, equivariantly for substitution. None of these
Cech constructions is asserted as an existing Lean fact.

## Evidence and replay

The three archived Lean source files are not imported by the governed
project. The dedicated workflow prepares the pinned fresh audit workspace,
builds the imported modules and compiles the exact archived files, requiring
18 named standard-axiom receipts and checking the head and source hashes.
No local Lean, Lake or Elan executable was available at publication, and the
first fresh replay failed: in `coordinates` the `rw` could not see the
iterate through the subtype's `fun n => …` application. A `show` restating
the level-`n` goal fixes it (follow-up PR); all 18 receipts are then
standard-axiom. No proof-bank or ledger files are changed.

Run the bounded independent Python calibration from repository root:

    python3 archive/2026-12-02/h4-foundation/replay_h4.py | diff -u archive/2026-12-02/h4-foundation/replay.expected.txt -

Domain: all binary (36) and ternary (1728) substitutions with nonempty images
of length <=2; compare accumulated literal iterates with least endpoint-map
closure of interior pairs. Nonerasing maps imply the accumulated legal-pair
recurrence; once stationary it remains stationary. Four fixed rational-length
systems check the positive-length normalized path segments; none is a
universal or Pisot-corpus census. All eight output lines matched locally
before publication (the earlier local log's separate compiler-unavailable
annotation is excluded from the expected stdout). The Python script is an
archived exploratory calibration only, not canonical theorem-support code.
Mojo unavailable locally; a canonical kernel is not proposed here, and
no proof/claim promotion is based on these finite controls.

## Negative controls

An enlarged Fibonacci language including 11 is flap-closed but not the exact
legal language. Identity and constant-zero bonding maps on [0,1] are homotopic
but their inverse limits are respectively an interval and a singleton. The
finite controls exercise these distinctions; they are not topological proofs.

## Non-claims / remaining gaps

No graph realization, projection continuity, exact collar-fiber theorem,
projection surjectivity, topological inverse-limit equivalence, homotopy
invariance, Cech continuity, cellular comparison or H4 endpoint has been
compiled here. No C4, residue exclusion, claim status change or PSC closure.
Next: construct K_epsilon and the continuous source-bound collar projection.
Candidate integration into the governed proof bank requires separate
registration, regenerated audit inventory and successful fresh closure checks.

**December 5 continuation locator (historical baseline above unchanged).**
See [the actual-hull H4 development](../../2026-12-05/h4-topology/README.md)
for the now-compiled collar topology, actual inverse histories, Čech
continuity, homotopy and finite-stage cofinal-star comparison. The new
candidate consumes these original foundation modules byte-for-byte.
Its remaining comparison witness is `GeometryPathBinding.edgeSums`;
recognition remains an explicit Lean premise. No governed H4 or PSC
promotion follows from the historical or new candidate receipts alone.
