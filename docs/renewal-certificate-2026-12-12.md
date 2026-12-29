# Ordered renewal certificates: exact finite replay for #46

**Status:** candidate executable certificate interface; independent Python
controls passed locally. Canonical Mojo source has not been compiled in the
local executor (Mojo/pixi unavailable); require the dedicated exact-head
hosted replay before accepting the producer. No new mathematical claim-bank
status is proposed.

## Work shown

### Assumptions and hypotheses

Pinned starting point:
[PSC main ce761cb9b32f8fd6905454a1efb5386447e1e75e](https://github.com/larsbx/pisot-substitution-conjecture-research/tree/ce761cb9b32f8fd6905454a1efb5386447e1e75e),
after #716. Reuse the exact finite terminal-child normalized BPA builder,
the labelled first-return and renewal-address machinery, and the existing
reverse-BFS distance routine. The substitution is given as three literal
nonempty words over `0,1,2`; no determinant restriction or stable-space
lattice assumption. A successful finite closure for a literal substitution
does not require assuming stationary PDS, or even the Pisot property.
The finite mathematical G1 and certificate obligations remain distinct.

### Derivation / reduction

The canonical bounded builder returns the normalized finite carrier (or
refuses). For each noncoincident state include both orientations, and for
each identical-track coincidence include only that state. This recovers
the actual ordered graph: inflation commutes with track-swap and its cut
positions agree because equality of the two prefix populations is symmetric.
Both ordered swap seeds are supplied for each unordered swap. For each
parent the producer reconstructs all literal ordered children, in
equal-Parikh cut order, checks each child against the carrier and its
corresponding normalized row, and **does not deduplicate occurrences
with the same target**. The independent oracle independently reconstructs
the complete normalized closure and the ordered rows without importing
the canonical graph.

Then an actual ordered multi-source BFS establishes reachability of every
record, least discovery depth and one deterministic predecessor/ordinal
path to an initial seed. Since every seed belongs to the carrier and every
actual (nonterminal) child is retained, all reachable states belong to it.
Since every record has a literal path from a seed, the carrier contains
no extra states. Together these establish exact finite terminal-child
closure for one substitution, not just a forward-closed superset.

Each state retains its actual top/bottom words, all packed ordered letter
pairs, and the full prefix-defect vector path. An edge retains the
literal child ordinal (with repeated target indices preserved) and both
cut endpoints as positions in the inflated parent tracks. Every interior
zero-return cut is further bound to its actual top and bottom source
occurrence indices, within-image digit positions, signed integer source
defect and the exact affine identity `M delta + correction = 0`. Endpoints
do not pretend to be interior marked cuts. Discovery predecessor + edge
ordinal records preserve replayable ancestry through arbitrary many
literal factorization steps.

The output's maximum first-return length and greatest least discovery
depth are exact over this finite carrier. The independent reverse
multi-source BFS computes the least depth to an actual labelled
coincidence for every state: `-1` means none, not successful zero. When
the nonproductive count is zero the maximum finite distance is a
uniform *selected* coincidence-path bound for this literal carrier.
These are effective per-substitution results after successful closure,
not a uniform bound over all substitutions or all arbitrary seeds.

### Evidence and replay

The local Python oracle uses unbounded integers, literal substitution,
exact prefix counts and independent BFS. Run:

```sh
python -m pytest tests/test_renewal_certificate_oracle.py
cd kernel
rev="$(git rev-parse HEAD)"
pixi run mojo run -I . renewal_certificate.mojo 1/0112/001 "$rev" > /tmp/renewal.jsonl
python ../oracles/python/renewal_certificate.py /tmp/renewal.jsonl --source "$rev" --sigma 1/0112/001
```

The required external source revision is echoed in the versioned JSONL
header; the independent consumer checks against the caller's pinned
source revision and literal substitution, not merely against the data's
self-description. A header alone does not authenticate a producer
execution; the workflow checks out the exact head before producing and
replaying its records.

The named retained-long-word calibration from the standing PIP corpus,
index **540**, is `01/22/100`. Recovering the historical 48,020 length
now provides actual evidence:
[`long-witness.json`](../evidence/renewal-certificate-2026-12-12/long-witness.json)
stores both complete 48,020-letter words, their initial ordered swap
`21/12`, the 47 successive literal child ordinals and cut spans, and
maximum prefix-defect infinity norm 12. Independent literal replay starts
from the seed, expands and cuts each step, rejects forged ancestry,
and compares both actual strings. Its census index is checked independently
against the existing exact PIP corpus routine.

Independent reconstruction of the complete terminal closure for this
specimen yielded the following finite accounting (Python; not a claim
of a local Mojo replay):

| quantity | result |
| --- | ---: |
| normalized states | 1,502 |
| ordered states | 3,002 |
| literal ordered edges | 60,762 |
| interior cut addresses | 57,762 |
| largest first-return length | 48,020 |
| greatest least discovery depth | 55 |
| greatest least coincidence depth | 6 |
| nonproductive states | 0 |
| ordered expansion units (one-side lengths) | 16,424,208 |

### Negative controls

The independent replay refuses omitted, duplicated, permuted or extra
state/edge/cut records; wrong source identity or literal substitution;
forged orientation, seed, discovery parent/rank, child ordinal/target,
span, occurrence indices, prefix defect or affine equation; false
summary; wrong field types and duplicate JSON keys. It also refuses
budget exhaustion. A finite non-PIP identity substitution gives six
ordered nonproductive states, demonstrating that finite closure alone
does not imply a labelled coincidence.

The producer inherits the canonical state count and individual
first-return length caps, and additionally checks a one-inflation upper
bound plus total ordered row expansion cap. Cap exhaustion produces no
complete receipt, not a proof of an infinite graph. These resource
caps are explicit; no claim of termination regardless of resource
budgets is made.

### Non-claims / remaining gaps

The certificate concerns swap-seed reachable ordered **terminal-child**
first-return states for this one substitution, including actual ordered
marks. Coincidence states are not expanded; the larger full-child
closure is not independently enumerated here. Relative address data
are not identified with labelled words. No arbitrary labelled pair of
bounded discrepancy is claimed reachable. The retained long witness
is not a population-wide maximum theorem, and the finite examples
do not solve the general G1b-2 mathematical problem.

This advances #46's effective support, ancestry and replay requirements.
Parsing/reifying the serialized records into a native Lean certificate,
and composing their completeness with `BHPisotFiniteBPA` and the
independent #44 source-bound mathematical transfer, remain separate
obligations. No issue closure follows from this executable candidate.
