# PSC #46 · Packed renewal graph and FIFO

This is a separate refinement of the two compiled guard projections in [#755](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/755).
Keep [#46](https://github.com/larsbx/pisot-substitution-conjecture-research/issues/46) open.

## Work shown

### Assumptions and hypotheses

The producer alphabet has three letters. The abstract machine uses byte addresses,
8-byte qwords, 24-byte word headers and 48-byte state records. Each live span supplies
its alignment, initialized length, capacity and address extent. The two arithmetic
builds retain the register and helper assumptions in [the guard audit](../renewal-machine/guard/README.md).

### Derivation / reduction

* [Memory.lean](Memory.lean) proves the effective addresses recover the specified data.
  [Packed.lean](Packed.lean) puts the image headers at byte 8, begins the graph at byte
  80, and appends all letters in order. Splitting the list at any descriptor identifies
  its base pointer and both lengths. [Writes.lean](Writes.lean) proves checked append
  and disjoint prefix copying, including a frame for cells outside the destination.
* [Counter.lean](Counter.lean) and [AppendPair.lean](AppendPair.lean) relate the
  two disjoint writes to the signed count differences. A zero unequal count is exactly
  the permutation test. [Cursor.lean](Cursor.lean) and [HeapScan.lean](HeapScan.lean)
  step through the two input words and image headers. With nonempty images they
  realize the same stream as concatenation. [ReductionLoop.lean](ReductionLoop.lean)
  proves that the loop returns the normalized child prefix before the first oversized
  block, with the excess flag. [Adjacency.lean](Adjacency.lean) uses canonical closure
  to show every loaded child row resolves in full, in order and with multiplicity.
* [Containers.lean](Containers.lean) uses a head-indexed array and a hash map from
  ordered pairs to discovery IDs. Duplicate suppression happens on dequeue. Each
  insertion gets the previous array size. The simulation preserves the queue suffix,
  the reversed discovery list and the finite set of seen states. [Completeness.lean](Completeness.lean)
  transfers the covering-set theorem to this implementation without requiring a
  successful receipt. Every child slot is charged. Refusal agrees with the native
  run at the same analysis fuel.
* [ReadLoop.lean](ReadLoop.lean) iterates over the live state array, compares both
  tracks, skips terminal coincidences, reads the substitution length for each letter
  and uses the compiled inner and cumulative guards. Its complete recurrence equals
  the projected guard walk, with a separate charged index for the first excess.
* [Native.lean](Native.lean) connects the map lookups, repeated child slots, order and
  expansion units to the canonical wire receipt. The two orientations of each
  nonterminal state have equal expanded lengths. [EndToEnd.lean](EndToEnd.lean)
  derives the storage bound from the accepted caps. For any canonical receipt
  the constructed packed graph returns the exact recorded total on both projections.

### Evidence and replay

The renewal machine workflow rebuilds the standalone producer and passes its four
raw streams through the native checker. The same isolated Lean 4.36.0 build imports
the original guard modules and audits 81 named declarations here. [Probe.lean](Probe.lean)
checks both guard projections on the packed graphs, covering 1,580 states and
30,885 normalized child occurrences. It compares every loaded row against the
corresponding serialized child IDs and checks exact and one-short caps. Follow the
[parent replay instructions](../renewal-machine/README.md) to reproduce this check.
Use the workflow on the particular commit as the verification record.

### Negative controls

The kernel rejects wrapped and misaligned reads, missing cells, null and overlapping
destinations, a full append, and capacity overflow. The existing standalone job checks
state, length and expansion refusal and direct raw replay. No successful receipt
is constructed from a refused run.

### Non-claims / remaining gaps

The heap is a constructed witness. It does not capture a running process. The FIFO
uses the native normalized child list and a structural key. The live Mojo token encoder,
hash table layout, probing, allocation and relocation, handling of the omitted suffix in the physical queue,
full source-to-instruction control-flow simulation, and serialized writes remain open.
The loop result concerns the specified memory model and recorded arithmetic blocks.
It gives no unconditional closure, rank or integral packet theorem.
