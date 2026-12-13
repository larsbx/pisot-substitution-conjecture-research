# Actual placed geometry, balanced completion and coincidence rank

This is a proposed source-bound continuation, not a second proof of the
external edit estimate. The native alphabet is `Fin 3`, the geometry is
the existing `LengthSubst`, the realization is the actual compatible
history `PeriodicPartnerRealization.realize`, and rank is the exact
`CoincidenceRank.HasCoincidenceRank` used in the earlier rank-two assembly
(with `hullUniformity` on the ordinary local hull).

## 1. General potential-packet realization

The packet `p=(a,b,d)` stores an ordered label pair and the integral vector
of top minus bottom proper-prefix counts. For each coordinate, let positive
and negative parts be `d⁺, d⁻`. Form the explicit ordered prefixes `u,v`
with Parikh vectors `d⁺,d⁻` by ordered letter replication. Define

    top    = (u a)(v b),
    bottom = (v b)(u a).

Select the occurrence immediately after `u` and `v`, respectively, in the
first blocks. Both total words have the same Parikh vector, and the
selected marks have exactly the original packet, not just the same label
pair or physical offset. Strict overlap of the packet is exactly strict
overlap of these literal marks by `MarkedPair.overlaps_iff`. Thus an
arbitrary integral strict packet is an *actual generation-zero packet of
some balanced word pair*. This pair is not in general a legal patch, nor
asserted to be a specific swap-seed iterate.

With the all-balanced edit estimate (derived from the common swap bound by
the separate balanced-word extension), the native #709 theorem applied to
that balanced pair gives a path to a diagonal from every strict integral
packet. No finiteness, legality of the constructed words, or assumed
coverage of arbitrary-source potential packets by a single swap seed is
inserted. The literal irreducibility and exact length row are retained in
the estimate-to-integral-diagonal implication.

## 2. Literal placed lift of every path

For actual placed sets, a packet is realized by two actual labelled tiles at
starts x,y satisfying offset(d) = x−y. A native `DigitStep` specifies
actual two source-image marks with ordered literal proper prefixes r,t.
These occur in the actual native placed images of the parent tiles at
βx+length(r), βy+length(t). Their difference is exactly
β offset(d)+length(r)−length(t), the quantity of the canonical
`offset_affine` theorem. Thus compositional induction on an actual
`InteriorStep` path gives one common witness depth for every placed
realization of its initial packet. A diagonal is a common labelled tile
with the same exact start. This lift uses neither a changed incidence
convention nor a postulated edge relation of a hull cover.

## 3. The actual compatible history and the finite bounded carrier

If two actual tilings have equal zeroth torus coordinates, their native
vector lifts G(U)−G(T) are in the integral lattice. The already-proved
`dot_realVec` states that the length coordinate of G(T) is minus the
origin tile's start. Hence the two actual origin tile starts differ by
offset(d) for an actual integral d obtained from that vector-lift
difference. Both selected origin tiles are half-open tiles covering 0,
so their strict interiors overlap on a nonempty interval (their right
endpoints are strictly positive and their starts are at most 0). Together
these yield an actual realized strict origin packet.

The uniform canonical bound on G(T) holds over the whole actual hull, not
merely periodic or zero-fibre tilings. Consequently all such differences
are bounded by 2K, so their integer coordinates lie in the finite box
[-ceil(2K),ceil(2K)]^3. Include the two actual origin labels and filter to
strict interior packets. A productive path for every such packet gives
a finite maximum witness depth D. The box is a proof of finiteness, not
an assertion that all candidates occur or that a bounded empirical sample
is a complete carrier.

## 4. Same-full-history pairs have arbitrarily large exact common windows

Choose a desired agreement radius R. Let r be half the minimum positive
tile length. Pick m so β^m r ≥ R. Desubstitute the given pair D+m levels
using actual bijective inflation. Equal FULL solenoid histories imply
equal zeroth torus coordinates at this selected level, including in the
nonunit case. Thus at some actual depth d≤D the chosen parents share a
common labelled tile. Center the exact agreement window on this tile,
which has half-width at least r. The remaining D+m−d inflation levels
give agreement radius at least β^m r, hence at least R, on the *original*
pair after a common translation. The existing ordinary-topology theorem
turns such exact windows into topological proximality.

This argument is general across actual same-full-history pairs; it does
not require rank-two twins, a periodic zero-fibre anchor, or a separate
primitivity or aperiodicity premise beyond the supplied actual data. It uses actual native PisotData
(the stable-series realization and bound), bijective inflation, positive
lengths and expansion >1, and irreducibility/length row plus the common
swap-pair quantitative assumption at the final consumer. The exact
left-eigenrow equation is itself derived from the native literal length
scaling in the intrinsic rank-one endpoint.

The existing canonical compact-Hausdorff hull uniformity takes ordinary
topological proximality to its exact uniform `Proximal` predicate. Since
all pairs in every actual factor fibre are proximal, each pairwise
nonproximal finite family has at most one member, and the singleton
family supplies cardinality one. The existing hull nonemptiness theorem
allows actual exclusion of every rank r>1. This is the exact same rank
definition as the prior C4 rank-two assembly; no identification of an
unrelated factor with the maximal equicontinuous factor is asserted.
No PDS, spectral isomorphism or arbitrary S-adic result follows here
without separate proved hypotheses. In particular the new native
implication cannot discharge the external proof's remaining literature
inputs. Accept only after exact source compilation and standard-only
axiom receipts; prior replay of #709 does not itself certify these new
modules.

## Local verification evidence

The seven final Lean source modules compiled under the exact Lean
4.34.0-rc2 toolchain (commit 6a10ac8c22beadecabdbb0919c2b50214762f91d),
using the rebuilt imports at source base
5c0212065a09741529cd8c1d6b4d6f6e497bbf83 and manifest-pinned external cache.
The root supplied the successfully compiled native BalancedExtension
module. The 31 unique recursive axioms receipts in `HullAudit.log`
match the exact endpoint list in `AuditC4HullQuantitativeBridge.lean`;
every receipt uses only a subset of `propext`, `Classical.choice`,
and `Quot.sound`. The native rank endpoint is
`Psc.C4HullSwapRankOne.rank_one_of_intrinsic_swap_bound`; determinant is
unrestricted. `Psc.C4HullSwapRankOne.no_higher_rank_of_swap_bound`
excludes any actual full-history factor rank strictly above one at the
stated hypotheses. The final archive still requires its own exact-head
fresh replay and repository acceptance; this local source compilation is
not a hosted CI or canonical proof-bank receipt.

The independent Python controls replay 6,561 literal signed packet
completions (1,041 strict positive overlapping centered placements,
66 boundary-only contacts, 5,454 disjoint). They reject changed sign,
unbalanced suffix and forged selected ordinal. An exact nonunit doubling
history control demonstrates why equal zeroth coordinate alone cannot
replace equality of full solenoid histories. These rational controls are
not claimed to satisfy irreducible Pisot hypotheses; they exercise the
literal realization contracts separately.

## Exact local verification

All seven final source modules compiled at Lean 4.34.0-rc2 using rebuilt
pinned canonical and #709 imports. The combined audit emitted 31 unique
standard-only recursive endpoint receipts (see the recorded audit log).
Fresh aggregate hosted acceptance remains a separate gate.
