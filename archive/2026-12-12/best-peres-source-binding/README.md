# Exact Best–Peres metric correspondence (P0.5)

Pinned PSC base `ce761cb9b32f8fd6905454a1efb5386447e1e75e`,
tree `463129c57190618bc9decef3ed7bd5ad8748e60a`.
Pinned Best–Peres source `84f475a9b5fa8d0163fb2604c584fbd2ad70ce65`,
tree `675194eb56917e55656bda13c7b13f7594bd659f`.

## Statement and scope

The native endpoint is `Psc.BestPeresSourceBinding.terminates_from_source`.
It takes an explicit proposition `Pisot.AlignedEstimate`, positive native
Perron lengths, expansion, irreducible literal incidence, the Pisot
companion-root condition and a fixed irreducible balanced block.
There is no determinant, unit, or legal-language premise. It concludes
literal BPA termination with coincidence. The related
`potential_productive_from_source` gives a finite interior-step path
from any positive-interior integral packet to a diagonal packet.

The estimate is the inequality projection of the actual pinned
`Pisot.TransposedEstimate`, whose constants precede the letters and depth.
The shared proposition is identical source compiled at two toolchains.
The original proof `Pisot.transposedLetters` is projected at Lean 4.24.0;
the native consumer is checked at Lean 4.34.0-rc2. These are **separate
kernel checks**, not a common Lean environment or a theorem-object import.
The native proposition remains an explicit hypothesis, not an axiom.
The projection is expected to retain exactly four declared literature
inputs plus the standard Lean axioms. No claim is made that those inputs
are discharged here.

## Literal correspondence

- `substWord_eq`: actual upstream flatMap equals native substitution.
- `length_eq`, `tagged_eq`: actual map-sum and zipIdx coincide with
  native physical length and the ordered List.ofFn proper-prefix tags.
- `lcs_eq`, `edit_eq_count`, `aligned_eq_count`: actual source LCS
  definition and insertion/deletion edit metric equal the native
  directed count for equal-size tracks. Substituted transposed words
  have equal letter counts at every depth.
- `matrix_rat_eq`, `charpoly_eq`, `source_lengths`,
  `source_irredPisot`: actual row-count matrix is the transpose of
  the literal native incidence, with equal rational characteristic
  polynomial. Positive length scaling supplies the upstream roof;
  irreducibility, the eigenvalue equation, the monic integral incidence
  polynomial and the actual companion-root condition give IrredPisot.
- `image_nonempty`: positive scaling rules out empty images.
- `source_estimate_to_swap`: nonnegative constant follows at depth zero;
  the inequality has the same exponent and uniform quantifier order.
- `balanced_estimates_from_source`, `potential_productive_from_source`,
  `terminates_from_source`: reuse #716's actual all-balanced-pair
  extension and integral packet completion, #709's native diagonal
  consumer, and canonical finite Pisot packet cover.

This is a source-bound quantitative transfer, not a new unconditional
native PSC, a uniform least-depth bound, hereditary/inevitable termination
of arbitrary paths, arbitrary abstract carrier realization, or general H4.
The stationary PaperLib result and native G1/renewal certificate work are
separate.

## Source extraction

`prepare_source.py` checks both revisions, both trees, the complete
upstream Words and Statement SHA-256 digests and the exact #710
BestPeresReverse blob. It extracts the upstream prefix through aligned
with its original declaration bytes and a namespace close; and the
native ordered-tag sections with only import/namespace wrappers.
Generated source digests are fixed. The unrelated upstream Laurent
algebra declarations do not elaborate against the native Mathlib API;
they are **not** ported or silently changed. The complete original source
is rebuilt for the original-toolchain projection.

## Reproduction

Use the complete source checkouts with the pinned commits available:
```sh
A=archive/2026-12-12/best-peres-source-binding
python3 "$A/prepare_source.py" --repo "$PWD" --upstream /path/to/upstream --out /tmp/psc-source-candidate
python3 "$A/check_source_metric.py" | diff -u "$A/controls.expected.txt" -
python3 "$A/replay_lean.py" --repo "$PWD" --candidate /tmp/psc-source-candidate \
  --lean /path/to/pinned/lean --packages /path/to/manifest-pinned/.lake/packages \
  --out /tmp/psc-source-fresh --jobs 2
```

The new workflow independently builds the complete upstream project at
its own original toolchain, checks the two projection receipts, freshly
replays the 44 native modules (four candidate modules) and checks all
17 exact unique standard-only native receipts, and runs the independent
integer/rational controls. It compares current head reached Git source
blobs with the pinned base; stale source cannot be hidden by an archived
replay. The independent Python control is a small verification oracle,
not a replacement for the Mojo research kernel. The oracle includes
nonpositive roof, unequal-size, label-only and source-slice refusal
controls, and does not purport to establish a universal bound.

Local isolated candidate compilation succeeded for all four modules;
the 40 reached native dependency source files and existing compiled
objects were checked against the exact pinned DAG. The 17 native axiom
receipts agree with `receipts/expected-axioms.json`.
A complete clean source replay and original-toolchain projection remain
acceptance gates. No canonical theorem-bank entries or issue closures
are proposed by this archive.

**Reconciliation after #722.** Historical local replay remains attributed to the original base above. The current hosted native source replay now pins main `17a355f2ecebfda199a3eb16ef2b087bab74bec9`, tree `d09e71c436b0f9a97f3fcb281b12750bf4c35a75`, containing the actual Cyclicity compatibility proof from #717. The exact-current-source comparison remains enforced and fresh 44-module/17-receipt replay is required; no old compiled receipt is relabelled.

**Reconciliation after #727, #729 and #728.** Native replay now pins actual main `23b5101ca5f90628f5a59f67796b03cf3bb764ac`, tree `3553b2fd6b35dab0d80749c7e955e926d61baced`. The prior head ca4ae320 failed its native gate and repository proof-bank checks on the stale generated inventory inherited before #727. The original Lean 4.24.0 projection and independent controls passed in run 49051750781 (jobs 150882214917 and 150882214622); these historical receipts are not relabelled. The merged #727 corrects the generated proof bank and preserves public Cyclicity vector definitions, using kernel-checked closed-entry lemmas. Current-base proof-bank consistency passes locally. All four candidate proof modules and exact receipt specification, original upstream source and historical extraction pins remain byte-identical. Require a new exact-head fresh replay of 44 modules with all 17 unique standard-only native receipts, original-source projection, controls and repository checks; do not promote archival scope.

**Reconciliation after the Lean 4.36 numeral-normalization repair.** The
current source replay pins commit
`542b17100d31e9621eb3c322afe89a0bf5b71b5c`, tree
`02339b5f53cd90f54a5325d7989360d2c2655369`.  That commit preserves the
public Cyclicity definitions and theorem statement while replacing the failing
closed-`Fin` equality normalization tactic; its Cyclicity blob is
`03dba144aa6e62780636daa4ad8780b99bbc7840`.  The prior exact-head run's
stale-source refusal is retained as a successful control.  Acceptance still
requires the new exact head to prepare the original source parcel, rebuild all
44 reached modules, and produce all 17 unique standard-only native receipts.

**Cyclicity successor verification.** Exact-head G1 runs 49183206187 and
49251608045 showed that one-pass and two-pass numeral normalization both leave
the closed `Fin 3` conditionals under PaperLib's Lean 4.36 toolchain. The
successor uses a post-expansion simplifier before `ring`. The Best–Peres gate
must replay from a source base containing that exact candidate rather than
silently accepting the previous Cyclicity blob.

**Post-merge exact-head verification.** #730 merged before the dependent
Best–Peres source-bound job completed; main then advanced to
`fd23f3c080c213cc4358dc2c8ba23f2926cde177`. The original source projection,
four candidate modules and 17 named standard-only native receipts are
unchanged. Rerun the exact original-toolchain projection, controls and fresh
44-module native source closure on the same reviewed verification head; do not
relabel the pre-merge queue or earlier stale-source refusal.

**Explicit-matrix source-plan refresh.** Exact-head run 49317874830 preserved
the successful original-source projection and independent metric controls,
but the fresh native job correctly refused the older source plan after
`PscVerif/Cyclicity.lean` changed. Job 151752736893 and artifact 16772185395
(SHA-256 `e4d147a9476672934dd5b6527f8164def2a620891ab84afd8fc0532be2f8f2ee`)
are retained as that refusal. The successor pins commit
`3a0a40efb656a272d0a9926236237b0a3d7dce66`, tree
`e731e185a4fcda7d7b4caeef57a103fb96d9eced`, which contains the explicit
nine-minor exterior-square source that passed the PaperLib 4.36 predecessor
build. All four Best–Peres candidate modules and all 17 receipt names remain
unchanged; a fresh exact-head 44-module replay is still required.
