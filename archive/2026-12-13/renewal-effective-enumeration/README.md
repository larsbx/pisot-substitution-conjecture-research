# Effective native renewal enumeration (#46 P1.2)

**Result.** The actual ordered terminal BPA carrier is computable by finite
saturation whenever its mathematical finiteness is known. An explicit finite
envelope of cardinality N gives a discovery budget N−6 and, for every
productive reachable state, a selected coincidence-path bound N−1. Neither
requires a supplied list of actual reachable states. The nonunit scope is
unchanged.

## Work shown

### Assumptions and hypotheses

One literal ternary substitution, with the six distinct ordered swap seeds
and coincidence states terminal as in native `ChildNC`. The total enumerator
accepts a proof of `(bpaStatesNC s).Finite`. The imported stationary G1 route
would supply this premise at its proved scope once its independent source
replay is accepted. This archive does not import the other Lean toolchain or
assume that acceptance. Numeric a priori budgets use a certified finite
superset or a certified word length bound on both tracks; selected hit bounds
require productivity, not mere closure.

### Derivation / reduction

In [NativeEnumeration.lean](NativeEnumeration.lean), starting at the actual
six seeds, a round unions the existing finite set with the actual ordered
`red` rows of each nonterminal state (only state membership is deduplicated).
The new set is literally exact, and `mem_layer_iff` proves membership iff
there is a path of length at most the round index. Equality with the next
set proves full closure, and `fixed_exact` identifies it with the actual
native seed-reachable set.

If the round changes the set, cardinality increases strictly. Once a round
is stable, every later round is stable. Thus at most N−6 strict rounds fit
inside an N-element envelope. A singleton start gives N−1; if its state is
productive the stable singleton closure contains some diagonal and
`productive_hit_card_bound` gives an actual path of that length or shorter.
This is a selected path, not an inevitability assertion.

For a certified maximum track length L, let W(0)=1 and W(L+1)=1+3W(L).
The explicitly defined finite word universe contains exactly all words of
length at most L and has cardinality at most W(L). Its ordered pair product
has cardinality at most W(L)². Consequently the numerical discovery and
selected-hit budgets W(L)²−6 and W(L)²−1 follow; the capped algorithm does
not construct that exponentially large envelope.

Most importantly, `enumerateNative` is a total executable Lean function:
its termination proof uses the decreasing difference between the finite
native cardinal and the current known cardinal, but the finiteness proof
and measure are erased at runtime. The actual loop receives only the
substitution and finite starting set, adds literal rows, and stops at
equality. `scan` is the independently usable capped counterpart; exhaustion
returns none and never an incomplete accepted carrier.

### Evidence and replay

[Source pins](source-pins.json) bind all ten reached native sources on
`17a355f2ecebfda199a3eb16ef2b087bab74bec9`, the exact #721 graph projection
at `739ac6fdefaed41c42ed435ae86f10ea9f691a39`, and exact #718 Python oracle
at `dfc13b113f60560320f0aa0245b216c072be72e2`. Local Lean 4.34.0-rc2
compilation with `-DautoImplicit=false -DwarningAsError=true` matched all
ten native source bytes to the cached dependency closure, found all
[15 named standard-only recursive receipts](receipts/axioms.log), and ran
the [following exact controls](receipts/controls.log):

| Literal | States | First stable round | Productive |
|---|---:|---:|---|
| 1/0112/001 | 136 | 10 | yes |
| 01/02/0 | 11 | 2 | yes |
| 0/1/2 | 6 | 0 | no |

The controls compare the total and capped outputs with the independent
oracle's complete state set and test every least discovery rank, not merely
cardinalities. A dedicated workflow rebuilds the pinned native source closure
and compiles the exact pinned graph projections and this module before
replaying those controls. The fresh hosted gate remains necessary; local
source-matched cache replay is not a full fresh dependency build.

### Negative controls

For the two productive cases one round less than the actual maximum rank
returns none. Identity is finite but nonproductive, separating closure from
coincidence. Word-envelope counts for L=0 through 5 are checked independently
against the recurrence.

### Non-claims / remaining gaps

This is an executable Lean reference model and a proof of the finite-closure
contract, not a replacement for the indexed canonical Mojo producer.
The length bound L is still an input to the explicit numeric budget; obtain
it directly from certified packet/field root bounds in subsequent work.
The current saturation implementation revisits rows and is not a claim of
scalable 48,020-word witness replay. Full serialization, actual producer
provenance, exact root/mass binding and independent long-witness Lean replay
remain. Full hull conjugacy P0.2 remains independent. No claim status or
#44/#46 closure follows solely from this candidate.
