# Actual collar projection and exact cellular-path comparison

**Current status, December 5 reconciliation after #694:** the original
written candidate below is now locally kernel-replayed after the repairs
documented at the end of this note. All 30 named receipts pass; the first
hosted candidate run failed, and the repaired head still needs fresh
hosted verification. The [H4 topology continuation](../h4-topology/README.md)
constructs compact Hausdorff quotient, graph gluing, homotopy and Čech
continuity, and proves its actual collar and path parameterizations agree
with this archive. The final nerve edge-sum binding and the circle-phase
assembly remain separate. The historical status and evidence below refer
to the original submitted candidate, not the repaired one.

**Status: written proof of the tree-phase collar/path fragment, with uncompiled Lean candidates and independently executed bounded arithmetic controls. Not a new kernel-certified theorem.** Baseline `7b92dbf600883f1e7778ba05adcb7a8c6c305a29` (merged #691). Read #693 at `97a7f4815052152fb2024de2851d57a4efff012d` as a separate written H4 checkpoint, not a verified kernel development or a dependency to merge here. The source modules are `PeriodicPartnerHull`, `PeriodicPartnerLocalHausdorff`, `PeriodicPartnerHullLeft`, `PeriodicPartnerHullPatches`, `BargeDiamondPresentation`, and `BargeDiamondRelative`. This increment avoids the full Čech nerve and direct-limit naturality obligation by proving the direct path-sum formula needed by the tree-phase argument.

## Work shown
### Assumptions and hypotheses

A finite nonempty alphabet with decidable equality; positive length vector of a nonerasing literal `LengthSubst S`; expansion β > 1. The graph realization needs a nonempty legal hull and a common placed primitivity level `∃ e, ∀ a c, ∃ t, (a,t) ∈ S.supertile c e` (the input to `window_occurs`). Ordinary compactness and Hausdorffness use the repository's ordinary `LocalHull` results. Recognizability is not needed for projection, cell paths or their cochain identity; surjectivity of inflation is needed for surjectivity of the bonding map, and bijectivity for the inverse-level phase approximation in #691. Choose m=min length, r=m/(4β), δ=βr. Then 0<r<δ and 2δ<ℓ(a) for every a. No Pisot, twin, or coincidence-rank hypothesis enters these finite/geometry statements. Retain those additional assumptions for the application to the tree-phase contradiction.

### Derivation / reduction

**1. Actual quotient and closed relation.** `collar S r T` is the set of the actual placed tiles of T whose half-open supports meet the open interval (-r,r). Equality of these sets is exactly `Agree r T U`. Let K be the Setoid quotient of the ordinary LocalHull by that relation, with the quotient topology, and p its projection. It is continuous and onto, with the asserted fibers by `Quotient.exact`/`sound`. The use of the quotient topology does not assume a topology on the set of finite patches. To prove the relation closed, take a point in its closure. For every ε>0 and n there are T',U' in the ordinary patch neighborhoods of T,U with T' and U' collar-equal. Given a tile (a,x) of T meeting the collar at z, choose η smaller than ε/2, 1 and half the distance from z to either window endpoint. Take n>|z|+3. Undo the shifts t,s of absolute value <η from those neighborhoods. The tile (a,x−t) of T' meets the collar at z−t and therefore belongs to U'. Transferring it via s to U yields (a,x−t+s). The same shifted witness is in the large window, and |-t+s|<ε. Existing `mem_of_approx` gives (a,x)∈U. Reverse the roles; the relation is closed. By the standard compact-Hausdorff closed equivalence quotient theorem K is compact Hausdorff (this final topological binding remains written in this packet). Inflation sends agreement at r to agreement at βr. Thus it descends to a unique continuous F with Fp=pΦ; if Φ is onto, so is F. This is the **geometric** map, retained in every inverse history.

**2. Exact finite graph realization.** For any placed tile (a,x), its support meets the collar iff x<r and −r<x+ℓ(a); the inequalities are strict. In a core chart a, coordinate u∈[r,ℓ(a)−r] reads the singleton {(a,−u)}. At an interior flap ba, coordinate v∈(−r,r) reads {(b,−v−ℓ(b)),(a,−v)}. At v=−r the left tile alone remains; at v=r the right tile alone remains. The min-length inequality makes these the only possibilities: the unique tile containing the origin covers the whole collar, or one of its endpoints is in the open collar. In the latter case exactly its adjacent tile also meets the collar. Uniqueness at every point gives the exact displayed sets; repeated labels do not collapse distinct placed tiles. Translate a genuine seam to the origin and use `mem_legalSeams_of_origin` to prove legality. Conversely `contains_supertile_of_level` and `shifted_supertile_subset` with the common primitivity level realize every legal seam and letter in an actual hull tiling, giving anchored representatives. On a closed edge interval use u↦p(T−u) for the appropriate anchored T. Joint translation continuity gives continuous traces. Exact fibers make these independent of the choice of anchor. Two singleton patches are equal iff their letter and start match. Two doubleton patches are equal iff the two ordered labels and the cut match (their starts are strictly ordered); singleton and doubleton cannot agree. This proves precisely the endpoint identifications of `bdSrc`/`bdTgt`, with no extra gluing. Take the finite disjoint union of the closed chart intervals and identify their indicated endpoints. The maps descend to a continuous bijection to K. The source is compact as a quotient of a finite union of compact intervals and K is Hausdorff; hence it is a homeomorphism. These compactness/homeomorphism assembly steps are written, not asserted as compiled endpoints. No arbitrary flap-closed superset replaces `legalSeams S`.

**3. Actual trace transport.** From literal translation covariance, F(p(T−u)) = p(Φ(T)−βu). For an input tile a, the actual anchored image contains the placed word σ(a) starting at 0. Its origin coordinate sweeps [δ,βℓ(a)−δ] = [δ,ℓ(σ(a))−δ]. For a flap ba the anchored image contains the adjacent terminal child b'=last(σ(b)) and initial child a'=first(σ(a)), meeting at 0. The scaled coordinate sweeps [−δ,δ], never meeting another boundary. Both statements follow from the actual inflation definition and positivity, not an abstract graph endomorphism. `bond_trace` records the transport identity; its combination with the finite quotient graph identification is the geometric-to-path binding.

**4. Endpoint-fixed collapse and exact cochain formula.** On an output tile of length l at start s let its tip-collapse map be the normalized coordinate R(s+δ,s+l−δ,x), where R(lo,hi,x)=max(0,min(1,(x−lo)/(hi−lo))). Multiply by l−2r and add r for the actual core coordinate. The two outer tip segments of the tile core are constant at its endpoints. On a flap at cut c use R(c−r,c+r,x) (its natural coordinate). This map h fixes the graph vertices and agrees with the identity on flaps. Its straight-line interpolation to the identity in each tile core is continuous on the glued graph and fixes endpoints. Put G=h∘F. For arbitrary oriented cochain c, define the primitive along a finite placed word by summing each tile coefficient times its tile ramp, and each actual intervening flap coefficient times its flap ramp, over occurrences. It is zero at the left outer enlarged collar cut, and equals the full path sum at the right cut, by induction: lengths >2δ and r≤δ make every internal tile and flap traverse precisely once in the positive direction. On an input flap the two child-core ramps are constant throughout [−δ,δ], while its seam ramp changes from 0 to 1. Thus the increment on a tile edge is Σ_{b in σ(a)}c(tile b)+Σ_{ba adjacent in σ(a)}c(flap ba), and on a flap is c(flap(last σ(b), first σ(a))). At the endpoints G sends starts and ends to the corresponding first/last child vertices. These are exactly `bdMap₁` and `bdMap₀`, including repeated occurrences and transient flaps. For an arbitrary circle map h₀ on K, choose real vertex lifts. Its lifted edge increment differs from the integer edge winding by the difference of those vertex lifts. The difference telescopes along the oriented path; full traversal therefore gives precisely the integer cochain pullback plus endpoint potential. A continuous homotopy from F to G gives a bounded real correction to the circle phase (lift the ratio homotopy from 1 on compact K). Thus using G for circle phase increments is legitimate, **not** using G in place of F for inverse limits.

**5. Binding to tree-phase.** The written fragment removes the need to assume the collar projection/path comparison as independent hypotheses in the #691 argument: under the stated hull and placed-primitivity assumptions, use these concrete constructions. Iterating the path sums agrees with `TreePhaseDraft.pullIter`; invoke the verified normalization when H¹(ER)=0, preserving every transient flap. The subsequent phase approximation, bounded Pisot discrepancy, compact skew-product correction, and exclusion using oddness and regional proximality are still separate formal obligations. The full Čech identification in #693 requires additional nerve/cofinality and direct-limit naturality work; it is not claimed here.

### Evidence and replay

```
python3 archive/2026-12-05/collar-path/check_collar_path.py | diff -u archive/2026-12-05/collar-path/collar-path.expected.txt -
bash archive/2026-12-05/collar-path/replay.sh /tmp/collar-path-receipts
```

The first command passed twice locally. Exact Fraction arithmetic. Exhaustive finite domain: 729 ternary constant-length-two substitutions with unit lengths; 325 further substitutions over length row (1,1,2), β=2, all positive images of length ≤3 satisfying the eigen-length identity. No primitive/Pisot screening. There are 3,162 tile-path identities, 4,838 flap-path identities, 42,806 literal tile-chart readouts, 43,542 literal flap-chart readouts, 16,490 subinterval sums, 43,542 collar classifications, 9,676 exact boundary singleton checks, 1,458 same-label flaps, and 2,016 transient-input-flap paths. The chart controls use synthetic exterior contexts for local extraction, not assertions of global legal hull realization. The independent computations are literal half-open membership and cumulative actual cell-coordinate classification, interval overlap integrals, and clipped ramp sums. Breakpoints and midpoints include all collar and collapse joins. A mismatch aborts. The script is an exploratory calibration, not a Python-only canonical kernel; Mojo remains canonical for executable research implementations. Lean/Lake/Elan and Mojo are absent in this environment. `AuditCollarPath.lean` names 30 proposed endpoints; no fresh kernel acceptance or axioms receipt is claimed. The proposed separate read-only workflow uses pinned prerequisite builds, source identity and existing fail-closed receipt verifier. Shell syntax and exact arithmetic replay pass locally. Full repository/pin replay was not run here.

### Negative controls

Boundary touching under non-strict inequalities spuriously retains another tile; same-label flaps must retain two distinct starts; a fabricated illegal seam is refused; δ<r fails to traverse the full flap on the scaled input interval. One-letter images still cover exactly one full tile core. The graph topology and homotopy proof is universal written mathematics, not deduced from these finite cases. Do not assume that homotopic bonding maps have homeomorphic inverse limits, or that incidence alone records all internal flap contributions.

### Non-claims / remaining gaps

The two Lean candidate modules must be elaborated and repaired if necessary using the pinned dependency chain; 30 proposed endpoints are not 30 audited endpoints. The compact Hausdorff quotient and glued-interval homeomorphism, endpoint-fixed homotopy on the actual graph, full circle-lift correspondence and iteration assembly remain written rather than kernel-certified. No proof-bank or claim-governance promotion, no recognizability result, actual twin construction, H4, C4, nonunit rank-two theorem, or PSC closure. The source baseline is pinned; reconcile with later main and with #693 without losing append-only ledger entries. No remote writes, PR or merge are part of this continuation.

## 2026-12-05 correction and source-bound local replay

Exact #694 head `57715def6c3866690744ee958b6f12b678c2b106`, merged as
`6727b0e8d132e03b316cdc3e245089e41f90c7b5`, had a failed dedicated
[run 47574947619](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/47574947619),
job `145846021661`: after **2,230** prerequisite jobs built successfully,
the compiler looked for `PscVerif/PeriodicPartnerLocalHausdorff.olean`
inside the source project rather than the Lake build directory. This is
not hosted acceptance of the original Lean code.

The repair preserves the 30 endpoint statements and scopes:

- Place candidate sources in a separate fresh directory and append that
  directory to Lake's `LEAN_PATH`, never prepend the governed source tree.
  Check pinned project sources, compare exact candidate bytes before and
  after compilation, require all 30 standard-axiom receipts and fail on
  `sorryAx` or compilation errors. Fetch the complete dependency closure
  of the existing five build targets, with no source slicing.
- Give `Quotient.mk` the explicit collar setoid rather than relying on an
  absent typeclass instance. Mark real ramps and their primitive
  noncomputable. Use the existing `Rat.cast_list_sum` and map composition
  facts to avoid the local polymorphic cast/rewrite failure.

Local pinned Lean `4.34.0-rc2` (commit
`6a10ac8c22beadecabdbb0919c2b50214762f91d`) compiled both repaired modules
with all 2,230 prerequisite jobs and all **30** audit declarations;
only `propext`, `Classical.choice`, `Quot.sound` occur. The unchanged exact
rational exploratory replay matches `collar-path.expected.txt` byte for
byte. The complete H4 candidate replay additionally includes these two
modules and the five `H4CollarInterop` endpoints, giving 116 H4 receipts
and 30 collar-path receipts under the same explicit hypotheses. Tree-phase's
five existing endpoints also pass a separate local replay, not a new phase
theorem. No proof-bank promotion, mathematical scope expansion or claim
of hosted acceptance of the repaired revision. Mojo-first H¹ calibration
is the distinct required native gate of the H4 workflow.
