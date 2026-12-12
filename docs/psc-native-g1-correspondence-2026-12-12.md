# Native stationary G1 and renewal finiteness — PaperLib source bridge

**Scope:** mathematical finiteness of the actual ordered reachable balanced-pair carrier for a fixed primitive irreducible ternary Pisot substitution, including nonunits. This direct backward route is separate from establishing a measurable conjugacy of the general native hull with the PaperLib suspension. It is also separate from computing a serialized certificate.

**Acceptance:** this is a source-attributed proof candidate until the exact-head dedicated replay verifies all named endpoints and standard-only recursive axiom sets. No new canonical proof-bank registration or independent specialist review is asserted.

## Why use this route?

[#711](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/711) bound the external stationary theorem to native literal words, incidence and Perron lengths. [#716](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/716) then derived arbitrary integral overlap productivity, uniform selected BH paths and an actual history-factor rank result conditional on the native uniform Best–Peres tagged estimate. Its [dedicated replay](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/49035485191) passed, including [fresh Lean](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/49035485191/job/150829209056). The explicit estimate premise remains. Do not identify that conditional theorem with an unconditional native proof.

Rather than translate the entire external dynamical space or cross Lean toolchains by assumption, recover the actual literal common-descendant statement inside the pinned Liu–Liu/PaperLib proof and feed it into the already verified native finite-carrier construction. This uses no circular appeal to the desired BPA finiteness.

## Work shown

### Assumptions and hypotheses

Baseline `ce761cb9b32f8fd6905454a1efb5386447e1e75e`. Upstream [PaperLib c563da3cfb34c6d5f92a43ef54308b0029b3ff4e](https://github.com/google-deepmind/formal-papers/tree/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e), Lean 4.36.0 and its pinned manifest. The native standing alphabet here is `Fin 3`: require primitive column incidence, irreducible rational characteristic polynomial with root `β > 1`, other complex roots nonzero and strictly contracting, and actual positive Perron lengths (constructed in PaperLib). Primitivity supplies nonerasing images; no determinant-one or legal-swap premise. The upstream common-parent lemma applies to every finite alphabet of size at least two; the existing native packet/BPA consumer is ternary.

### Derivation / reduction

1. In [NativePacketRank.lean](https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/NativePacketRank.lean), the regular-packet construction of a nonzero closed cycle with normalized coefficient mass tending to zero requires positive fibre rank, not rank greater than one. The rank-greater-than-one hypothesis is used separately to extract disjoint parents in the contradiction. Factor the small-cycle parcel out with its actual compact history, phase, separation and measure-null conditions intact. [NativeHistoryRank.lean](https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/NativeHistoryRank.lean) supplies positive finite rank and all required conditions on the actual realization.
2. Reuse the finite independence and closed-cycle comparison machinery in [GeneralConjecture.lean](https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/GeneralConjecture.lean) and [CycleComparisonGrowth.lean](https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/CycleComparisonGrowth.lean). The resulting common-descendant statement concerns two positively overlapping population-positioned parents at any integral offset. A shared descendant has the same letter and the same full population vector, not merely its scalar physical height.
3. The native packet residual is top-minus-bottom, so for upper start zero the lower start is minus that residual. Use the literal occurrence-list membership theorem (prefix, selected letter and suffix) and #711's word and incidence dictionary to obtain the native `GeometricF.EdgeCoincident` proposition. The existing `GeometricF.edgeCoincident_iff_overlap_productive` reconstructs strict ancestry; the inverse of `packetOverlap` binds each literal child to its two actual `Mark` values. This reaches native `InteriorStep` paths ending in a labelled integral diagonal.
4. Apply `BHPisotFiniteBPA.terminates_of_pisot_all_source_exit`. This constructs finite closed strict support from Pisot contraction rather than assuming it, then proves finite reachable terminal states and productive coincidence for every **fixed** irreducible balanced starting block. The finite union over the actual `Descendants.seeds` yields finite `bpaStatesNC`; `finite_bpaStates_iff` gives the full ordered carrier. The positive Perron vector can be obtained from the actual native arithmetic hypotheses via the #711 dictionary.
5. G1b-2 asks for the discrepancy-restricted reachable carrier at any fixed radius. It is a subset of the actual ordered finite carrier (manuscript Proposition 4.11, label `lem:G1-assembly`); normalization by the side-swap quotient also preserves finiteness. This is a direct sufficient route to the mathematical statement, not a proof of every suggested renewal-address pumping mechanism.

### Evidence and replay

See [the isolated source archive](../archive/2026-12-12/paperlib-native-g1/README.md). Do not combine project-compiled objects from two toolchains. Rebuild the pinned upstream imports and actual native source dependency closure under Lean 4.36.0. Verify exact source and toolchain identities, all expected named axiom receipts and the absence of project axioms or proof holes. The native-only adapter compiled successfully after two elaboration repairs (explicit packet extensionality arguments and fully qualified occurrence residual), on 31 freshly rebuilt actual native dependencies under the pinned Lean 4.34.0-rc2 environment. All nine recursive axiom receipts were precisely standard-only; the archive contains their source-bound local log and receipt. This is conditional on the actual common-descendant premise, not a proof of the final cross-toolchain endpoint. The dedicated gate expects 37 named receipts, including six exact reused source dictionary declarations: do not infer completion from this expectation. The local dependency download initially exceeded available executor memory; the narrower source closure and fresh hosted replay avoid relying on partially compiled outputs.

### Negative controls

- The declared Hollander–Solomyak literature megatheorem in `CoincidencePillar.lean` is about a return-prefix formulation; do not use it as an all-swap or standard-only proof.
- Preserve positive interior, original ordered prefix/letter/suffix and integer coordinates. A physical position collision alone does not certify an integral diagonal. Boundary contacts, wrong sign, forged ancestry, omitted sources and repeated occurrences must not be equated with exact paths.
- The native finite-versus-productive Thue–Morse, zero-return versus labelled coincidence, and Fibonacci terminal/full carrier controls remain relevant; no non-Pisot conclusion.
- The union over **all** arbitrary input blocks is not finite: the pairs `(a c^N b, b c^N a)` have bounded interior discrepancy for all N and are valid starting blocks. The proof takes each such fixed starting block separately and only unions the finitely many repository swap seeds. The claim is not a universal bound over arbitrary input words.

### Non-claims / remaining gaps

Provided the new exact-head proof passes, [#44](https://github.com/larsbx/pisot-substitution-conjecture-research/issues/44) can close at its mathematical ternary native G1/renewal finiteness statement. Transfer executable deliverables to [#46](https://github.com/larsbx/pisot-substitution-conjecture-research/issues/46), including:

- canonical Mojo-first source-complete labelled ordered first-return enumeration from every actual seed;
- exact finite support, every ordered child occurrence, deterministic least discovery/first-hit depths, length/cardinality bounds and source/ancestry identities;
- versioned deterministic machine-readable witness export retaining long actual words, explicit incomplete/cap/out-of-range refusal and independently replayable certificates;
- actual serialized Lean reflection and fair distinction of mathematical existence from computed witnesses.

The full P0.2 native-hull dynamical conjugacy and wider proof-bank registration, independent C4 mechanisms, stronger global constructive uniformity, all-alphabet native generalization and nonstationary results remain separate. The exact proof and an executable enumerator are distinct achievements.
