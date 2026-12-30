# Native track bounds and deterministic renewal replay

PSC #46, P1.2, 29 December 2026. Based on [#753](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/753) at `aaffe83059de50a71db0e2ca74afd6ff7b4019f8`. The [original proposal](https://github.com/larsbx/pisot-substitution-conjecture-research/blob/e430863d5b8e4eab8c6a6903ddf2dbc56a3ad391/docs/g1-ranked-cover-2026-12-28.md) used the [#752](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/752) ranked-cover route.

For the literal images \(0\mapsto 1,\ 1\mapsto 0\,1^k\,2,\ 2\mapsto 001\), `Psc.G1Family.tracks` bounds both tracks of every pair in the repository's `bpaStatesNC`. Its only hypotheses are \(1\le k\) and membership of the pair. The cover, real root, positive lengths, incidence power and productivity witnesses are constructed inside Lean.

| Parameter | Strict native packets | Maximum labelled rank | Bound on each track |
|---|---:|---:|---:|
| 1 | 653 | 14 | 86,093,442 |
| 2 | 147 | 6 | 131,072 |
| 3 | 75 | 5 | 156,250 |
| 4 | 67 | 4 | 93,312 |
| ≥ 5 | 67 | 4 | \(2(k+2)^6\) |

Packet counts refer to strict overlaps. The normalized and ordered word-pair graphs can have different sizes. For example, at \(k=2\) there are 147 packets and 136 ordered word pairs.

The second endpoint, `Psc.PacketWire.Bound.producer`, starts from an accepted #728-format record for a ternary substitution. It produces a successful normalized FIFO run whose orientation lift is exactly the native carrier. The two retained examples use different substitutions and algebraic data.

## Work shown

### Assumptions and hypotheses

The alphabet is `Fin 3`. The native state set uses the six ordered swap seeds and stops at coincidences. Integral displacement zero alone is insufficient. A packet must also carry equal letters to be diagonal. The graph at \(k=5\) includes two extra projected edges relative to \(k=4\). The literal checks imported from #753 include both cases.

### Derivation / reduction

1. `Root.lean` brackets a real zero of \(t^3-kt^2-2t-2\) in the exact intervals certified for the three small cases and in \((k,k+2)\) for the tail. The sign tests use strict inequalities. Neither a floating-point root nor uniqueness of the positive root is required.
2. `NativeDigits.lean` identifies literal marks by their prefix counts. Both directions of `digit_iff` matter. Every actual child must be covered and every selected certificate step must be realizable. `NativeGeometry.lean` proves scaling for \((x,x^2,x+2)\), entrywise positivity of the incidence square, the two physical margin identities, and seed coverage.
3. `NativeCover.lean` takes the preimage of the checked records under the injective native packet encoding. Least labelled ranks give well-defined ranks. `native_cover` supplies all three fields of #726's `RankedCover`. The theorem `actual_length_bound` now applies directly. `NativeSize.lean` uses strict search-tree ordering to rule out duplicate keys and realizes every row as a native packet. `size` and `depth_eq` give equality for the cardinality and maximum rank.
4. Write \(L=2(k+2)^{D+2}\), \(W(0)=1\), \(W(n+1)=1+3W(n)\), \(S=W(L)^2\), and \(m=k+2\). The ordered scan needs at most \(S-6\) rounds. From any reachable state a chosen coincidence can be reached in at most \(S-1\) steps. These are existential path bounds. They do not require every branch to hit.
5. `ProducerBudget.lean` derives a sufficient normalized FIFO fuel \(3+S(Lm+1)\) from **any** ternary track bound. A visit appends at most one slot per inflated letter plus one residual slot. Duplicates are charged. `Expansion.lean` also bounds ordered expansion by \(\max(Lm,2SLm)\), charging both orientations of each nonterminal row. `Psc.ProducerBudget.producer` specializes the construction to the family.
6. `QueueMarker.lean` proves that stopping a row before extending a block past the cap preserves the entire prefix before the first oversized child. The marker replaces the rest of the queue. If a marker is pending, earlier states can still be visited. Children appended behind the marker are immaterial. State exhaustion takes precedence at the marker. `Refusal.lean` interprets each returned status for actual reachable states. Fuel exhaustion by itself proves no resource violation.
7. `Canonical.lean` applies an additional pass after the repository's raw v1 JSONL decoder. It reconstructs normalized FIFO order and the ordered tree from roots and literal child IDs. The array records the first discovery on enqueue and retains repeated ordinals. `provenance_unique` proves that identical roots and child rows determine the parent, ordinal, seed and depth of every accepted state. `Determinism.lean` proves that any two successful runs on the same substitution give the same ordered layout, even with different caps.

8. `PacketWire.lean` extends the #728 projection decoder. It re-encodes every field in canonical JSON with a final newline and compares the entire string. The seed IDs are the sorted indices of recorded packets realized by seed marks. Each row is the lexicographic enumeration of top and bottom occurrence positions, retaining repetitions as triples of target ID and both positions. `geometry` proves that membership at these positions agrees exactly with strict interior for a real root obtained by IVT. This uses the checked algebraic classifier, strictness of every recorded packet and closure under **all** literal interior steps. `located` proves that looking up the reconstructed ID recovers the child. `Bound.exactBytes` binds the canonical data to the input, including the rank list, algebraic coefficients and budgets.

### Evidence and replay

**Local result.** The combined Lean 4.36.0 run exited successfully. All 143 named recursive receipts used only standard axioms. The run compared 14,641 small word pairs and accepted the long witness, four valid graph records and two full packet records. It refused 9 long-witness, 3 provenance and 10 packet mutations. The combined source reported a deprecation warning for `if_neg` in the pinned #728 code. The driver was checked for staging, batch assembly and receipt validation. These are local results. Hosted integration and human review remain pending.

Use Lean 4.36.0 with built Mathlib v4.36.0. From the Mathlib checkout, set `PSC` to the absolute repository path with this patch applied and run

```sh
lake env python3 "$PSC/archive/2026-12-29/g1-native-family/replay.py" "$PSC" --batch
```

The driver checks 67 source blobs, stages clean copies in a temporary directory and builds the native dependencies. It adapts only the two strong-induction case labels in each of `RenewalReflection` and `PacketLengthBound`, with a byte-for-byte round trip. It separates four upstream decoder modules at their command-line entry points. The #728 projection is placed in a namespace and imports the Lean JSON API directly in place of the unused CLI decoder. No tracked dependency is edited. The batch option processes the final declarations in sections under one import header. Omitting the flag selects separate modules. The audit checks named recursive `#print axioms` receipts against `propext`, `Classical.choice` and `Quot.sound`.

### Negative controls

The four small JSONL records come from the pinned independent Python oracle. Three adversarial variants must pass the old local checker before the new check refuses them.

| Control | Local equations preserved | New check |
|---|---|---|
| 00/00/00, state 6 | Child slots 0 and 1 at parent 0 have the same value | First ordinal |
| 1/0112/001, state 6 | Parent 1 supplies another shortest path in place of parent 0 | First parent and seed |
| 1/0112/001, pairs starting at 7 and 10 | Both orientations, all references, cuts and summaries are relabelled together | FIFO order |

`BoundedRows.lean` checks partial and complete identity runs, simultaneous state and length refusal, insufficient fuel, terminal handling and a blocked child followed by a short suffix. The retained long witness uses **01/22/100**, a different substitution. Its replay checks the 47 cuts, exact two words and maximum defect. Nine corruptions exercise the source revision, images, seed, ordinal, span, truncation, word, length and defect.

The packet fixtures are #728's Tribonacci (31 packets, D=4, K=3, L=256) and nonunit (147 packets, D=6, K=2, L=131,072) records. The controls change the edge list, literal position, seed list, rank, cubic, length coefficient, budget and primitive exponent. An extra key tests the full-string check. The Lean parser itself rejects a duplicate key. The independent rational oracle also runs its own eight mutations.

### Non-claims / remaining gaps

These natural-number caps are conservative and can exceed the v1 eight-digit fields. They do not authorize truncation, overflow or a widening of the schema. The formal model does not verify machine integer arithmetic, compiled Mojo execution, or byte-level JSON parser correctness. The #728 adapter checks the existing canonical packet format, including its power limit of 100. It proves sufficiency of the supplied ranks. It does not demand least ranks or exclude redundant strict packets in arbitrary covers. Least-rank and exact cardinality claims above use the #753 family proof. The extra provenance gate is an opt-in Lean consumer. The existing hosted producer and its default consumer are unchanged. Long-word ancestry is one witness, not a replay of all 3,002 ordered states. Keep #46 open. No #44 correspondence or spectral claim is made.
