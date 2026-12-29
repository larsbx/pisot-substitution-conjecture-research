# Native FIFO completeness and finite budget boundary (#46 P1.2)

## Work shown

### Assumptions and hypotheses
Use the actual normalized rows and carrier from #740 and native ordered reflection #721. The canonical vendored builder appends literal normalized children in row order and suppresses duplicates on dequeue. Terminal coincidences have empty rows. The reference worklist uses complete rows, with a finite analysis fuel; it does not model the actual streaming early-refusal optimization or the underlying hash-table implementation.

### Derivation / reduction
Maintain a set of visited states, reverse first-visit order, and a FIFO of pending literal slots. Every visited and pending state is native reachable; all roots and all children of visited states are either visited or pending. A successful empty-queue result therefore equals the actual normalized carrier. The order has no duplicates and reifies the visited set. For a finite containing envelope D with card N, row-size bound B and sufficient state/length caps, queue length + (N - visited cardinality)*B bounds remaining dequeues. Each skipped duplicate decreases the queue length by one; each new visit consumes one slot and appends at most B slots. Start with three roots; sufficient fuel is 3+NB. This fuel counts reference dequeue steps, not CPU time or memory. Successful return also retains the declared state and length caps; failure under insufficient fuel is not a mathematical negative result.

### Evidence and replay
Independent ephemeral exact JS reconstruction compared full dequeue-deduplicated and enqueue-deduplicated discovery sequences on four specimens; all exact orders agreed. Exact counts (normalized states, normalized literal edges, popped slots, duplicate slots, max row length): Tribonacci 6/12/15/9/4; nonunit 69/489/492/423/26; identity 3/3/6/3/1; difficult 01/22/100 1502/30381/30384/28882/306. New tracked oracle controls repeat this on the existing independent exact row code and check one-short fuel, state and length caps (12 refusals). Hosted Lean gate requires eleven named standard-only receipts and immutable #721/#740 source rebuild. No local Lean/Mojo run. The existing #740 producer and independent certificate replay remain separate.

### Negative controls
Insufficient fuel, state cap, and word length cap separately on all four specimens. Retain exact source lease, source pins, warning-as-error on candidate proofs, recursive standard axiom receipts. Identity remains finite but nonproductive.

### Non-claims / remaining gaps
This is a formal reference model candidate, not an all-input proof that the vendored streaming overlength marker and queue/dictionary machine execution refine it. Deterministic first-visit order is represented by the executable reference; the equality of enqueue/dequeue deduplication is bounded computational evidence, not a new general Lean theorem. A finite envelope is required for the fuel bound; native G1 supplies existence, not a representable v1 cap. No issue closure. Upstream #721/#740 acceptance and fresh exact-head checks required.

## Lint repair (December 23)

The hosted warning-as-error build refused three unused `simp` arguments and one no-op `change`. Removed those and the three local union facts that only fed the unused arguments, in `stableUnseen_append`, `stableUnseen_union` and `counted_enqueue_trace`. Statements, receipts checker, workflow and pins are unchanged. A local replay with the pinned Lean 4.34.0-rc2 and the workflow's flags compiled the pinned #721 and #740 sources and this file, with all 20 named receipts standard-only; the four exact controls and twelve refusals also passed locally. Hosted replay is still required.
