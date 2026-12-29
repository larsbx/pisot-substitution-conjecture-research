# Exact ordered renewal cut and joined reflection (#46 P1.2)

This candidate extends the finite ordered terminal BPA transcript projection.
It does not establish a new general convergence theorem or change a claim ledger.

## Work shown

### Assumptions and hypotheses

The alphabet is `Fin 3` and the input is one explicitly given nonerasing
literal substitution, with the native ordered swap-seed carrier from
`Psc.Descendants.bpaStatesNC`. The accepted transcript is finite. Its
source-revision header is checked against the independently supplied expected
revision; this is not by itself a claim that the source emitted those bytes.
There is no inferred arbitrary-carrier or arbitrary-rank extension.

Native sources are pinned to main
`17a355f2ecebfda199a3eb16ef2b087bab74bec9` in [source-pins.json](source-pins.json).
The graph-side reflection is reused from exact PR #721 head
`739ac6fdefaed41c42ed435ae86f10ea9f691a39`; independent fixture generation
uses the exact PR #718 oracle at
`dfc13b113f60560320f0aa0245b216c072be72e2`. Neither candidate is presumed
accepted on main. Source pins include the exact Git blob and SHA-256.

### Derivation / reduction

* [MarkedCutReflection.lean](MarkedCutReflection.lean) checks each source
  occurrence index, letter and within-image digit against the actual parent,
  not merely the image word or its Parikh vector. `address_locate` and
  `address_unique` use the native ordered locate map; `address_prefix`
  gives the literal inflated prefix. Repeated equal images are not collapsed.
* `cut_affine` uses native `OccurrenceTransport.residual_inflate`:
  the residual of the two inflated prefixes is the incidence matrix applied
  to the source defect plus the within-image prefix correction. All three
  integer coordinates are checked, with zero residual equivalent to Parikh
  equality; `cut_index_delta` proves the signed ordinal displacement is the
  sum of the integral source defect coordinates.
* `cutPositions` enumerates increasing proper zero-return positions in the
  inflated nonterminal row. `complete_cuts` proves both directions, and
  `accepted_cut_nodup` excludes duplicate positions. The checked row
  metadata also contains exact labels, signed prefix defects and ordered
  spans of the actual native reduction. Identical-track states are terminal,
  not inflated to fabricate further cuts.
* [DecodeCutMetadata.lean](DecodeCutMetadata.lean) decodes the original JSONL
  cut/metadata fields, checks sequential ownership, literal and source pins,
  and state/edge/cut counts, then constructs a proof-bearing
  `AcceptedMetadata` with exact row and complete-cut theorems.
* [JoinedReflection.lean](JoinedReflection.lean) consumes the same original
  transcript with the graph and metadata decoders and checks substitution
  and ordered state-pair equality. `AcceptedBoth.exactRows` identifies the
  rows with the actual native reachable carrier; `reachable_metadata` and
  `reachable_complete_cuts` bind all metadata and cuts to every reachable
  row. Consequently a fabricated graph, subset or extra row cannot obtain
  acceptance merely by supplying internally consistent cut metadata.

### Evidence and replay

The dedicated exact-head workflow **Native renewal cut and joined
reflection** independently checks all source pins, builds the reached native
modules from source using the repository's pinned Lean and Mathlib, checks
the #721 graph declarations and new archive declarations with
`-DautoImplicit=false -DwarningAsError=true`, and retains stdout and revision
receipts. It must find all 18 named graph receipts and all 21 named new
standard-only recursive axiom receipts (see [check_receipts.py](check_receipts.py)).
Ordinary native build retains pre-existing native lint warnings; they are not
suppressed. No existing gate is replaced or disabled.

The independent source oracle generates the following exact controls
using caps of 20,000 states, 100,000 edges and 20,000,000 letters, with the
same transcript passed to both consumers:

| Literal | Ordered states | Cuts | Productive |
|---|---:|---:|---|
| `1/0112/001` | 136 | 844 | yes |
| `01/02/0` | 11 | 14 | yes |
| `0/1/2` | 6 | 0 | no |

The identity is a finite nonproductive contrast, not a Pisot example.
[make_controls.py](make_controls.py) verifies the independent oracle source
hash and checks the positive transcripts with its independent checker.
[ReplayControls.lean](ReplayControls.lean) and [ReplayJoined.lean](ReplayJoined.lean)
are fail-closed: missing or invalid expected controls fail the run.
[RunJoined.lean](RunJoined.lean) accepts a supplied JSONL transcript, expected
revision and literal, returning a nonzero status on refusal. The
workflow is the executable replay recipe. The initial local logs are
from the prior cached native dependency closure; the source pin audit found
an updated Cyclicity module, so the exact current-source local replay is
separate from these preliminary logs. No full fresh local dependency build
or hosted acceptance is claimed.

### Negative controls

The standalone cut projection rejects 16 forged transcripts: labels and
prefix defects, row spans, source index and signed ordinal, source/scaled/
correction vectors, position, digit, boundary, owner, source revision,
and omission/duplication/reordering of cuts (with repaired counts where
applicable). The joined checker also rejects a forged graph child and a
forged graph rank. These controls test both components, not only a checksum
or a shared summary count.

### Non-claims / remaining gaps

This is a proof-bearing projection of parsed JSONL fields, not yet a full
strict serialization theorem: duplicate keys, normalized ID/orientation,
the remaining summary and budget fields and exact producer execution require
separate binding. No proof of successful long-witness replay, all-input
effective enumeration, field/root/mass witness, or independently accepted
native producer follows. The conditional finite graph scope and nonunit
constructive obligations for #46 remain; full hull conjugacy P0.2 is
independent. The main proof bank and claim governance are unchanged.
