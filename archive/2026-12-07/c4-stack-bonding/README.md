# C4: actual stack graph inflation and Čech binding

Research archive, 2026-12-07 (UTC). This is a locally kernel-verified continuation of
`archive/2026-12-06/c4-twin-transport`, on main baseline
`72cbed68132b63b668082706d266f9f350aa9ec7` (ordinary H4, PR #696).
The C4 predecessor was a separate staged, locally verified candidate, not part of
that main revision. The companion prerequisite patch contains that **unchanged**
archive; the new patch adds only this continuation and one dated ledger entry.

## Work shown

### Assumptions and hypotheses

Fix a ternary `LengthSubst (Fin 3)`, its `PisotData`, expanding `β>1`, a
common primitive supertile exponent, and bijective (recognizable) inflation.
For the local chain quotient retain the previously defined
`NoSmallDenseShift S (ε/2)` hypothesis. To select a collar internally it
suffices that this holds for all positive windows. The rank-two endpoint
uses the earlier theorem `noSmallDenseShift_rankTwo_of_detection`:
irreducibility of the rational incidence characteristic polynomial, rank
two in the concrete realization fibre, an actual hull point, and
`EigenphaseDetectsRP S`. The latter is a named **premise**, not an axiom
or a theorem newly asserted here.

The actual objects are the ordinary local tiling hull, the chain-collar
quotient by the exact finite collar-link equivalence, the global stack
quotient by the existing same-fibre dense-eventual relation, and the actual
geometric inflation bonding map. The global overlay label alphabet is not
substituted for the finite local graph.

### Derivation / reduction

1. **Arithmetic and forward-invariant cuts.** For a positive integer d use
   the additive group of physical coordinates x with d*x = ℓ·v for an
   integer vector v. Direct links between actual marked collars have
   undivided integer-length offset: equality of the concrete realization
   at level zero makes the difference of the two return lifts integral;
   the dot-product identity gives the origin-start difference, and the
   chart corrections are 0 or a tile length. Thus the finite direct
   segments, their bounded compositions, their endpoints, and saturated
   cuts can all be chosen in the divided group. Midpoints lie in the group
   with denominator 2d. A collar ε = ℓ(0)/d, selected for large enough d,
   satisfies the necessary smallness conditions.

   For an actual anchor with a tile start at zero and a marked coordinate
   with d*t = ℓ·v, choose at level n the actual tile start x_n containing
   the physical point β^n t. A bounded return lift u_n has ℓ·u_n=x_n and
   uniformly bounded stable projection. Then

       w_n = M^n v - d u_n ∈ Z^3,
       ℓ·w_n = d(β^n t - x_n).

   The second quantity is uniformly bounded by the maximum tile length
   times d. The stable projection of w_n is uniformly bounded by Pisot
   contraction plus the bounded return lifts. Hence w_n lies in a finite
   integral lattice ball. The origin offset and all finitely corrected
   marked coordinates lie in a finite set. **No discreteness of the
   projected real length module is assumed.**

   Take the finite forward orbit closure of the old vertices *and edge
   midpoints*. Pull it back to all marked representatives; each fibre is
   finite because the exact relation consists of finitely many
   translation segments. Insert these points as degenerate identity
   segments. They change the cuts but not the equivalence. The new
   vertex set is exactly the chosen forward-closed set. Midpoint insertion
   subdivides every old loop; a proper subinterval cannot form a new loop
   by oriented exact gluing. No loops or parallel-edge occurrences are
   deleted.

2. **Actual ordered paths.** A physical time belongs to a right-open
   tile or legal flap chart. Its whole closed chart is the actual
   translated collar path; both flap endpoints are included. At a
   vertex take the least next cut. This traces one complete positively
   oriented edge, with its actual physical length. The finite graph has
   a positive lower bound on edge lengths; induction on an Archimedean
   bound gives a finite ordered path between any two vertex times.
   It cannot stop inside an edge and cannot skip a cut. Applying this
   to the actual inflated anchor uses exactly the identity
   Φ(T−x) = Φ(T)−βx and the forward-invariant endpoints.

   `bond_trace_exists` and `ForwardGraph.pathMap_trace` certify the
   complete affine parametrization and incidence of the image word
   for each actual edge. `ForwardGraph.pathMap_length` proves that the
   sum of its occurrence lengths is β times the source-edge length.

3. **Finite-stage cohomology.** The realized graph's original exact
   gluing presentation supplies a loop-free finite open-star cover.
   The literal occurrence operator on cochains sums a target cochain
   along the complete image word. Telescoping proves it commutes with
   coboundary, so it descends to cellular H¹. Each actual affine edge
   traversal gives three open-star subintervals. Concatenating the
   ordered intervals and applying the existing H4 partition naturality
   theorem gives the exact cochain sum for every refinement and every
   target cocycle. Thus the finite-stage comparison is natural under the
   **actual** geometric bond, not an abstract isomorphism with a matching
   dimension. This discharges the previous graph path/edge-sum premise.

4. **Actual stack hull and ordinary model.** The existing stack-history
   homeomorphism gives a compact stationary presentation whose stage
   maps separate points. Apply the repository's degree-one Čech
   continuity theorem and the finite-stage naturality square. The result
   is an inflation-equivariant linear equivalence from the stationary
   limit of the literal stack graph H¹ to actual rational Čech H¹ of
   the global stack quotient. Composing the previously verified
   `stack_pullCech_injective` with ordinary H4 gives an injective,
   inflation-equivariant linear map into `BDH1 (ofSubst S)`.

5. **Edge operator binding.** The existing graded theory's
   `PeriodicPartnerGradedLift.edgeOp` on edge chains uses exactly these
   image words. Its matrix is the transpose of the cochain matrix in
   the coordinate bases; their characteristic polynomials are equal.
   This supplies a precise operator identification for the next spectral
   and graded-label obligations. No transient edge is silently removed.

Principal endpoints (namespace prefixes are Psc.C4...):

| Endpoint | Result |
| --- | --- |
| `C4ForwardRefinement.actual_forward_subdivision` | Actual finite invariant, loop-free subdivision |
| `C4ActualFlowPaths.flow_path` | Actual positive, length-preserving interval traversal |
| `C4ActualBondPaths.bond_trace_exists` | Literal geometric inflation path |
| `C4ActualBondPaths.ForwardGraph.stage_natural` | Finite-stage actual Čech naturality |
| `C4ActualStackCech.stackGraphH1`, `stackGraphH1_equivariant` | Actual stack H¹ direct limit with inflation |
| `C4ActualStackCech.stackToBD_injective`, `stackToBD_equivariant` | Actual pullback to ordinary BD model |
| `C4StackBindingEndpoint.rankTwo_binding` | Internal small-collar choice, conditional rank-two entry |
| `C4EdgeOperatorBinding.edge_matrix_transpose`, `edge_charpoly_eq` | Literal graded edge operator = dual cochain operator |

### Evidence and replay

- `C4StackBondingClosure.lean`: a single source unit containing the
  namespace-separated proof increments; no duplicated alternate
  proper-return construction.
- `AuditC4StackBonding.lean`: all 47 named endpoint receipts.
- `local-replay-receipts.txt`: pinned versions, exact hashes, receipt
  totals and axiom lists.
- `replay.sh PINNED_PSCVERIF_PROJECT FRESH_OUTPUT_DIRECTORY`: rebuilds
  the two existing verified archive prerequisites, checks shared source
  copies and prerequisite receipts, then compiles the exact new proof
  source and audit commands in one fresh translation unit. The existing
  fail-closed receipt checker rejects missing, duplicated or nonstandard
  axiom receipts and any failed or sorry declaration.

Local command-line verification used Lean 4.34.0-rc2 and Mathlib
`4edb0dbaa3b3cf729d86d1e2f035474d5ae2ac09`. The exact existing C4
and H4 replay source digests were rechecked (395 C4, 116 H4 topology,
63 H4 edge-sums receipts). The new exact translation unit was freshly
compiled: exit 0, 47/47 audited endpoints, only `propext`,
`Classical.choice`, `Quot.sound`. Compiler style/linter warnings remain;
there are no proof errors or sorry placeholders. The fresh *new* proof
unit was checked locally against those retained verified dependency
replays; the full from-scratch dependency rebuild script is supplied,
not itself rerun in this session. No hosted CI or governed promotion
is claimed. These are deductive Lean changes; no canonical executable
research algorithm was added and the Mojo-first kernels are unchanged.

### Negative controls

The source includes five kernel-checked controls: an empty walk cannot
connect distinct vertices; a reversed first edge is refused; the positive
three-occurrence walk is accepted; repeated occurrences contribute
their full multiplicities; parallel edge labels remain distinguishable.
The actual statements additionally require strict physical-time advance,
exact affine trace at every parameter, all cut representatives, and
coboundary telescoping. A graph chosen merely to have the correct rank
cannot satisfy the source-bound construction by that fact alone.

### Non-claims / remaining gaps

The local finite invariant graph, literal inflation bonding path,
finite-stage Čech map, actual stationary stack cohomology and its
actual equivariant injection into ordinary H¹ are now closed **under
the stated existing hypotheses**. The selected finite objects are
classical existence constructions, not a claimed executable enumeration
for arbitrary substitutions.

The general `EigenphaseDetectsRP` formalization remains, as do the
full nonunit stack/strict-carrier exclusion, raw occurrence-to-stack
word/graded-label binding, the needed spectral exclusion beyond operator
identification, other ranks, unit cases and governed C4/PSC promotion.
No unconditional C4 or Pisot substitution conjecture closure, merge,
publication or full-repository CI pass is asserted.
