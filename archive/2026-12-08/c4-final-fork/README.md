# C4 — final periodic stable fork on the actual strict system

This source-bound proposed increment completes the **fork obligation** of
`C4StrictAssembly` after [#700](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/700).
It composes the sibling [trace/cofactor and actual-count gate](../c4-trace-cofactor/README.md)
with the retained periodic-track geometry proofs and a new legal-subsystem
restriction. This is not a promotion of general C4.

## Work shown

### Assumptions and hypotheses

Let `S : LengthSubst (Fin 3)`, `data : PisotData S`, and
`hR : Bijective (inflateH (S:=S))`. Recall that the record supplies
nonempty raw images, positive physical lengths and the length eigen-equation.
Require `1 < S.β`, `1 < |det M|`, `0 < P`, and irreducibility of the
actual powered rational incidence characteristic polynomial. For the base
consumer take (P=1) and require only base irreducibility.
The only strict-system input is the existing
`StrictSystem (S.pow P).σ C`: finite nonempty carrier, irreducible balanced
noncoincident blocks, closed under the literal zero-return children.

In particular no separate legality of every state, abstract count bound,
assumed track map, injective pair, common-fibre condition or stable-disjoint
relation is required by the new final periodic-fork theorem.

### Derivation / reduction

**1. Derive a nonempty legal strict subsystem.**
A strict state is a pair of nonempty words with equal Parikh vectors,
but it need not already be a legal raw word on either side. Iterated
literal children form two ordered partitions of the respective
inflated parent words (`descendant_top`, `descendant_bottom`).
Because every carrier block has positive length bounded above on the
finite alphabet, physical length (β^n ℓ(c)) implies that the number
of descendant block **occurrences** is unbounded
(`descendants_long`). Distinct state names need not increase.

Take an iterate with more occurrences than the total number of raw
parent words on both tracks plus two. If an occurrence is not an
infix of one parent image on a track, it straddles a genuine parent
seam strictly in its interior (`bad_piece_seam`). The two block
partitions have exactly the same block cut positions in letter-count
coordinates by balance. Charge a bad occurrence to one seam on
one bad track, treating top and bottom seam index sets separately.
Ordered strict block interiors are disjoint, so this assignment is
injective on occurrences. At most (r+s+2) seam indices exist for
(r,s) parent words. The pigeonhole contradiction proves
`exists_two_good`, hence `exists_legal_state`.

For each side define `WordLegal` to mean literal infix of one
genuine supertile, not merely legal individual letters. Such words
are closed under substitution and taking literal infixes.
`legal_child` uses `red_top` and `red_bot` to prove both words of
every child of a good state remain legal. Thus filtering (C) by both
`WordLegal` predicates gives a nonempty strict subsystem (C'subseteq C)
that is forward closed (`legal_strict_subsystem`). Balance,
irreducibility as a block, and noncoincidence are inherited.
The selected strict system may be smaller than the input; no claim
of legality for every original state is made.

`wordLegal_seed` converts the symbolic infix into an actual placed
supertile patch by prefix length. `seed_of_power_wordLegal` uses the
actual exponent (P n) in the raw substitution, with identical
physical placement. All subsequent operators, literal descendants,
fixed counts and maps refer to the same selected (C').

**2. Recover the actual pair.**
Use the same literal length carrier and `topTrack`, `bottomTrack`
from the trace/cofactor archive. The real length evaluation is a
rational linear map intertwining incidence with multiplication by
the true dilatation. Its kernel is invariant under the actual
rational powered incidence. It is not the entire vector space because
a single basis length is positive. Irreducibility and
`Cyclicity.invariant_eq_bot_or_top` imply the kernel is trivial
(`length_independent_of_irreducible`). Equal physical prefix lengths
therefore imply equal Parikh vectors. Within an irreducible balanced
block there is no internal common cut; a coincident single tile
would make the block coincident or give such a cut.

Transfer the retained exact common-cut and local-disjointness lemmas
to this literal powered carrier. Equal ordered pairs of raw tilings
recover the common starting positions and the ordered word labels,
hence the actual carrier tiling (`literal_pair_injective`). All
literal pairs are disjoint as sets of positioned labelled tiles
(`literal_pair_disjoint`). This is strictly stronger than merely
saying a noninjective top map is a two-partner fork.

**3. Use the actual full base realization.**
The top and bottom tiles containing the origin lie in the same
carrier interval. Their starts differ by the physical length of an
integer Parikh-vector difference (`literal_origin_difference`).
A carrier fixed point of positive period (n) maps to two genuine
raw tilings fixed by the same (P n)-th inflation. The retained
periodic lattice-difference theorem gives equality of the **entire**
base solenoid realization (`literal_periodic_same_fibre`).
No injectivity of its zeroth torus coordinate is used.

The exact raw nonerasing inflation keeps at least one common tile
if there is one before inflation (`common_tile_inflate`).
Disjointness holds by semiconjugacy at every multiple of (P).
A common tile at any intervening (k) would persist to (P k)
((P>0)); this is impossible. Therefore
`literal_disjoint_all_raw_levels` includes every raw forward
iterate, including zero, not just the chosen positive-power levels.
Complete realization equality propagates by equivariance.
`rawStable_iff_stableRel` identifies this relation with the exact
archived ordinary-hull relation `C4RankTwoAnchor.StableRel`.

**4. Compose the positive-period collision.**
The trace theorem makes the endpoint-corrected fixed-point injection
impossible at some positive exponent. From two distinct carrier fixed
points with identical tops, injective pair recovery gives distinct
bottoms. They have the same full realization as that top and are
forward-stably disjoint from it. The three raw tilings have the
same positive raw return exponent (P n), not necessarily a minimal
period and not necessarily all pairwise disjoint.

The endpoints are:

- `C4FinalPeriodicFork.final_periodic_fork`: with explicit seed legality.
- `C4LegalStrictRestriction.periodic_fork_of_strict`: **without** the
  separate seed-legality premise, with the conclusion

  ```text
  ∃ n : ℕ, 0 < n ∧ ∃ A B E : S.Hull, B ≠ E ∧
    inflateH^[P*n] A = A ∧
    inflateH^[P*n] B = B ∧
    inflateH^[P*n] E = E ∧
    RawStable S data hR A B ∧ RawStable S data hR A E
  ```

- `stable_fork_of_strict`: the exact `StableFork data hR` of the
  earlier assembly (existence in the ordinary local hull).
- `base_stable_fork`: the earlier assembly's exact input
  `∀ C, StrictSystem S.σ C → StableFork data hR`, using (P=1).
  Its incidence convention is that of `C4ActualEigenphases.incidenceQ)
  (the same literal column count). It has no extra legal-state,
  pair-recovery, or relation premise.
- `no_strict_of_stable_unique` composes the above with the actual
  `C4StrictAssembly.no_strict_of_fork`, **conditional on**
  `UniquePartner (StableRel data hR)`. No uniqueness assumption
  is needed to construct the fork itself.

The proof is a classical existence theorem, not an implemented
algorithm to find a numerical return exponent or a finite bound on it.

### Evidence and replay

Baseline `33852d3a00901bc28744aa7acf071cdbc1eb7857` (the #700 merge);
Lean 4.34.0-rc2 commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`;
Mathlib `4edb0dbaa3b3cf729d86d1e2f035474d5ae2ac09`.

`prior-geometry/` retains the **unchanged** nine Lean source modules,
two audit files, original source and project-source SHA-256 manifests,
and original replay/checker from the separately saved
December 8 periodic-track geometry review
(`psc-c4-periodic-track-geometry-review.zip`,
original archive SHA-256 in `evidence/prior-review-zip.sha256`).
The original review's optional counting gate is now run against the
fresh trace predecessor, not accepted from its earlier olean output.

```sh
bash archive/2026-12-08/c4-final-fork/replay-final-fork.sh \
    PINNED_PSCVERIF_PROJECT NEW_EMPTY_OUTPUT
```

The combined gate launches the complete fresh trace/cofactor source
replay first. Then it prepares a new proof module directory,
rebuilds 19 additional complete canonical dependency modules
(51 distinct canonical modules overall), all nine retained geometry
modules, and the four new final-fork modules. It compiles three exact
archived declaration slices, checked by SHA-256:
`C4ClosedFibre.Rel`, `C4RankTwoAnchor.StableRel/toHull_iterate`,
and `C4StrictAssembly.StableFork/no_fork/no_strict_of_fork`.
Only import context and scoping are restricted; every used body is
verbatim. The complete ordinary-hull `CoincidenceRankFoundations`
module is freshly compiled. Together with the two trace slices this
is an isolated source-bound replay, not a full historic archive
chain or complete Lean proof bank. The exact original consumer
input type and contradiction body are checked; the full
`twin_of_intervals_fork`/ER consumer is not compiled by this gate.

The combined fresh replay exited 0 and accepted these receipt counts:

| Final-fork audit group | Named endpoints |
| --- | ---: |
| Retained actual geometry and counting | 66 |
| Exact archived consumer and canonical relation dependencies | 8 |
| Actual trace-to-periodic-fork composition | 22 |
| Exact ordinary-hull binding | 9 |
| Partition/seam charging and controls | 10 |
| Legal-subsystem restriction and bare strict fork | 17 |
| **New final-fork endpoints (last four rows)** | **58** |

The replay aborts on error, source mismatch, sorry, missing or duplicated
audit names or axioms other than the usual `propext`,
`Classical.choice`, `Quot.sound`. `evidence/` contains the
actual version, source, output hash and endpoint receipts.
Together the two stages accepted 338 receipt lines for 337 distinct
declaration names; `C4WordOperators.edgeOp_charpoly` is audited in
both an earlier group and the dependency group. Five declarations
have no axioms; all others use subsets of the three standard axioms.
There are 117 new named endpoints across the two new archives,
of which 58 are in this final-fork archive. A separate replay of
`check-replay-refusals.py COMPLETED_COMBINED_OUTPUT` refused all six mutated
inputs (missing, duplicated and substituted receipt, nonstandard
axiom, sorry, and substituted source byte); its positive control
rechecks all 17 legal-restriction receipts. The actual log is
`evidence/receipt-refusals.log`. The repository provenance gate
also passed; this does not assert a full Mojo, TLA+ or Lean proof-bank
replay.

No new executable mathematical machinery is added; the small Python
programs reproduce exact source groups and check receipts.

### Negative controls

- The original redundant ordered-pair control distinguishes a top
  collision from distinct companions. Its required injection is now
  proved.
- The retained equal-width reducible example rejects inferring equal
  Parikh vectors from equal lengths without the irreducible kernel
  argument. Transferring power incidence retains the powered hypothesis.
- The crossing control has identical flattened words
  `[[0,1]]` and `[[0],[1]]` but no containing single parent piece
  for `[0,1]`. Boundary-touch control confirms a seam equal to a block
  endpoint is not a strictly interior seam. Seam counting is on
  occurrences, so repeated labels cannot evade the bound.
- The trace gate retains the nonsemisimple/repeated-root, shared-root,
  empty/zero, nonmonic and unbounded-surplus controls; original
  finite-cutoff and unit-det obstructions are not relaxed.

### Non-claims / remaining gaps

This discharges the strict-system periodic stable-fork premise in
the **nonunit irreducible ternary** recognizable setting. It does
**not** prove stable uniqueness. The independent actual stack,
phase/eigenphase/interval certificate and physical-chain gates
remain distinct; so do the actual rank-two and eventual-range
premises. `twinRel_of_rawStable` only establishes the RP reading
under the explicit additional same-realization-to-RP interface.
It would be incorrect to claim `TwinRel` merely by replacing its
topological RP predicate by equal realization. No full Twin/ER
consumer, unit, higher-rank, PSC, BH or general C4 conclusion is newly
certified. No claim-status changes, hosted acceptance or independent
human review; no publication. The source is a local archive
candidate on the pinned main parent.
