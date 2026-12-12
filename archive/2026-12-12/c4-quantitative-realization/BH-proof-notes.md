# Source-native finite first-hit and swap-prefix bridge

Pinned repository 5c0212065a09741529cd8c1d6b4d6f6e497bbf83 (tree
0879338b42ac4c32901a3f1f97a43132f1d16bd4), Lean 4.34.0-rc2.

## Exact scope

For a ternary literal substitution with positive lengths, expansion greater
than one, exact scaling, irreducible rational incidence, and the **explicit**
Best–Peres tagged mismatch estimate, each actual member of the complete
native `seedPackets` set has a directed literal route to a diagonal. This
is the existing native forward bridge (#709), not a new assertion of the
external estimate.

1. Under the Pisot root condition, the canonical arithmetic theorem
   `BHPisotFiniteBPA.finite_closed_packet_cover_of_pisot` constructs a
   finite all-child packet cover. The literal seed-iterate coverage theorem
   implies that the actual `seedPackets` subset is finite; no guessed packet
   cap or carrier truncation is used.
2. A core directed-walk theorem deletes repeated-state prefixes and stops
   at the first target. The resulting vertex list is nodup and remains in
   the original closed carrier. Its edge count is strictly less than the
   carrier cardinality. The graph may still have infinite avoiding walks.
3. Specialize to the actual exact seed carrier, giving separately the
   diagonal and zero-integral-offset targets (BH). The latter can stop at
   unequal labels and is not identified with a diagonal by convention.
4. Lift the selected packet path to the exact whole-word marks, preserving
   its edge count and both ordered child digits. Arbitrary occurrences
   of the same packet admit that lift. The end words are exactly the
   substitution iterates, not merely a Parikh-equivalent proxy.
5. The first letters of the swap tracks `ab`, `ba` form an actual
   overlapping zero-offset packet. This packet is identical to the
   aligned singleton tracks `a`, `b`; lifting the path there obtains a
   literal prefix-Parikh `WitnessAt` for the same depth. The singleton
   tracks need not be balanced or legal factors. On all distinct literal
   swaps this is the exact input of the existing
   `StrictSystemCore.no_strictSystem_of_strongCoincidence`, excluding every
   canonical finite complete literal strict system. This last exclusion
   does not require a finite carrier or assume arbitrary C4 realization.

Consequently a closed finite literal StrictSystem cannot arise under all
actual swap estimates, but arbitrary noncanonical strict matrices,
coincidence-rank realization/failure extraction, external estimate
hypotheses, and H4 are not discharged by this result. The finite bound
depends on the given substitution and seed domain, not a uniform
family bound or an algorithm returning the exact minimum.

## Controls

Core directed graph controls explicitly verify a recurrent loop with an
exit (selected first-hit path exists but an infinite avoiding sequence
also exists), omission of the true exit fails all-child closure, and a
closed strict self-cycle has no goal walk. Positive strict overlap and
label/offset distinctions in #709 remain unchanged.

`BestPeresFirstHit.lean` and `AuditBestPeresFirstHit.lean` passed the
exact pinned core Lean with warnings-as-errors and 11 distinct audited
standard-only endpoints. `BestPeresBHBounds.lean` compiled with
`-DautoImplicit=false -DwarningAsError=true` against the freshly rebuilt
pinned source dependencies, and its dedicated audit passed 17 distinct
standard-only endpoints. One private-definition elaboration issue in the
aligned-swap membership proof was repaired by using the canonical nested
constructor rather than simplification; no mathematical premise changed.
The arithmetic specialization `BestPeresBHArithmetic.lean` also compiled
successfully with identical exact options, after source-bound rebuilds of
`ZeroFibreOverlap` and `BHPisotFiniteBPA`, and its four-receipt audit passed.
The shared replay parser independently confirms 32 unique standard-only
receipts across all three modules. See `receipts/bh-local-receipts.json`,
the archive SHA-256 manifest, and the exact audit logs. Fresh aggregate local/hosted
replay remains a separate acceptance gate.
