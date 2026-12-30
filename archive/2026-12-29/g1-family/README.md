# Exact ranked packets for (1, 0 1ᵏ 2, 001)

Independent replay, 29 December 2026. Research evidence for PSC #46 P1.2. Human review pending.

The proposed tail is correct. For every integer k ≥ 4 the least strict carrier contains **67 packets**, and the maximum shortest distance to a labelled diagonal is **4**. The two track lengths are each bounded by **2(k+2)⁶** by application of the existing track theorem. The graph changes at 5. The carrier and its distance function do not change there.

| k | States | Projected edges | Max distance to zero | Max distance to labelled zero D | Per-track bound |
|---|---:|---:|---:|---:|---:|
| 1 | 653 | 1,472 | 12 | 14 | 86,093,442 |
| 2 | 147 | 376 | 6 | 6 | 131,072 |
| 3 | 75 | 222 | 5 | 5 | 156,250 |
| 4 | 67 | 210 | 4 | 4 | 93,312 |
| ≥ 5 | 67 | 212 | 4 | 4 | 2(k+2)⁶ |

**Verification boundary.** All fifteen Lean source modules in this package compiled locally with Lean 4.34.1 and Std. The 66 named theorem receipts use only standard axioms. The geometry is generic over an ordered commutative ring and takes an explicit open interval hypothesis on the length parameter. The root argument below establishes that hypothesis on paper. The numerical budget is proved in Lean. Applying the repository's real-valued theorem to actual BPA tracks below is a mathematical composition. This package does not import Mathlib, identify its own types with PSC types in Lean, or rebuild the PaperLib chain. This archive leaves claim status unchanged.

## Work shown

### Assumptions and hypotheses

Use the [pinned proposal](https://github.com/larsbx/pisot-substitution-conjecture-research/blob/e430863d5b8e4eab8c6a6903ddf2dbc56a3ad391/docs/g1-ranked-cover-2026-12-28.md) and [merged #752](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/752). Read the family literally over the ordered alphabet 0,1,2. The scope is all six ordered distinct-letter swaps and the resulting seed-reachable noncoincident BPA tracks. Use integral top prefix minus bottom prefix throughout.

For k ≥ 1, put f(t) = t³ − kt² − 2t − 2. On t > 0, f(t)/t² = t − k − 2/t − 2/t² is strictly increasing. Its signs at k and k+2 are negative and positive, respectively, so the unique positive root β lies in (k,k+2). In particular β > 4 on the tail. For k = 1,2,3, let d = 10⁶. The respective lower numerators are 2269530, 2919639 and 3689095. The kernel checks d³f(l/d) < 0 < d³f((l+1)/d) separately. Thus l < dβ < l+1 in each case.

The lengths ℓ = (β,β²,β+2) are positive. The three image lengths in these units are β², kβ²+2β+2 = β³ and 2β+β² = β(β+2). These give exactly the scaling required by the track theorem. No spectral conclusion, irreducibility premise or uniformity across other substitution families is needed for this specialization.

### Derivation / reduction

**Strict geometry.** For a packet (a,b,x,y,z), write H = 2z + (x+z)β + yβ². The two tests are ℓ(a)+H > 0 and ℓ(b)−H > 0. These agree with [Packet.interior_iff_bounds](https://github.com/larsbx/pisot-substitution-conjecture-research/blob/e430863d5b8e4eab8c6a6903ddf2dbc56a3ad391/proof/PscVerif/PscVerif/OccurrenceTransport.lean). For q(t) = c+bt+at² on the tail, the coefficients in powers of β−4 are (c+4b+16a,b+8a,a). For a bounded bracket set h=l+1, u=h−dβ, v=dβ−l. Then u,v > 0, u+v=1, lu+hv=dβ. The identity

    d²q(β) = (cd²+bdl+al²)u² + (2cd²+bd(l+h)+2alh)uv + (cd²+bdh+ah²)v²

gives an independent integer test for the three small cases. All nonpositive coefficients exclude the margin, including an identically zero polynomial. Nonnegative coefficients with a positive one imply strict positivity. A mixed sign cannot be used as an exclusion. Signs.lean proves the identities and implications. Geometry.lean proves equivalence for literal children, accounting also for infeasible slices and out-of-window exclusions. The separate oracle encloses monomials on rational intervals for concrete cases.

**Seed and child enumeration.** Of 24 ordered mark pairs on the six seeds, 18 are strict. The incidence matrix has rows (0,1,2), (1,k,1), (0,1,0). The child offset is (y+2z,x+ky+z,y) plus the literal prefix difference. Small cases use the full Cartesian product of image positions. For the tail, a block records the marked letter, first prefix coordinate, interval of middle prefix coordinates and index shift. The last prefix coordinate is always zero.

| Image | Letter | First | Middle i | Zero-based index |
|---|---|---:|---|---|
| 0 | 1 | 0 | 0 | 0 |
| 1 | 0 | 0 | 0 | 0 |
| 1 | 1 | 1 | 0…k−1 | i+1 |
| 1 | 2 | 1 | k | k+1 |
| 2 | 0 | 0 | 0 | 0 |
| 2 | 0 | 1 | 0 | 1 |
| 2 | 1 | 2 | 0 | 2 |

For top interval [a,b] and bottom [c,d], every difference s in [a−d,b−c] occurs. All its witnesses have top count in [max(a,c+s),min(b,d+s)] and bottom count equal to top count minus s. This preserves repeated occurrences. The Lean word and address lemmas relate blocks and indices to the actual lists.

For each of 451 block pairs, the left margin at n=−3 and the right at n=3 are nonpositive by the coefficient test. Moving farther out subtracts a nonnegative multiple of β². Only n=−2,…,2 remains. Evaluate the affine endpoint conditions at 4 separately. At 5 and above a feasible strict slice must have lower endpoint slope ≤ 0 and upper endpoint slope ≥ 0, with both bounds valid at 5. Permanent exclusion uses the opposite slope and a failed endpoint at 5. A slice that could change feasibility later can be discarded when a strict margin already fails. Each retained slice is checked for persistence. The independent Python oracle solves the integer half-lines directly. It recovers 211 strict block slices at 4 and two more at 5. Deduplication is only for the projected graph.

The new edges run from (1,1,2,0,1) to (1,1,2,−1,0) and from (1,1,−2,0,−1) to (1,1,−2,1,0). For the first, the middle counts must differ by −4. This requires k ≥ 5. The reverse-sign case exchanges the two counts. No old edge disappears.

**Exactness and distances.** The oracle uses forward closure followed by reverse breadth-first search, starting separately at every integral zero and at labelled zeros. Each row has a strict seed or a predecessor of smaller forward depth. The kernel checks those witnesses, the sorted carrier, all strict seeds, and every literal child. Theorem generated_iff proves equality with the least generated carrier. No extraneous closed component is allowed.

A labelled rank is zero exactly at equal labels and the zero vector. Each positive rank r has an old successor of rank r−1. Every successor, including a new one, has rank at least r−1. Induction gives a path of length r and excludes shorter ones. The same local inequalities are checked for the unlabelled distance. The histogram on the tail in order 0 through 4 is (3,8,24,26,6). Witness.lean checks the following actual index pairs for every k ≥ 4.

| Packet | Rank | Next pair |
|---|---:|---|
| (2,2,1,0,0) | 4 | (0,2) |
| (0,1,−2,1,0) | 3 | (0,k−1) |
| (1,1,0,0,1) | 2 | (1,2) |
| (1,1,2,0,0) | 1 | (1,3) |
| (1,1,0,0,0) | 0 | terminal |

**Passage to tracks.** The square of the incidence matrix has rows (1,k+2,1), (k,k²+2,k+2), (1,k,1). All entries are positive for k ≥ 1, so K=2 works. The maximum literal image length is m=k+2. The kernel proves these facts from the actual words in primitiveSquare and imageMax_eq.

Identify each row with its two Fin 3 labels and integral coordinate function. Take the finite set of row packets and extend rank by zero off the set. Sorted keys and exact packet lookup make this well defined. The six marked swaps give seedsCovered by geo_seed. The matrix update and marks give precisely DigitStep, with strict target as in InteriorStep. Thus geo_closed and geo_descend supply the other two fields of RankedCover. With positivity, β ≥ 1, scaling and the positive square above, [#726 actual_length_bound](https://github.com/larsbx/pisot-substitution-conjecture-research/blob/e430863d5b8e4eab8c6a6903ddf2dbc56a3ad391/archive/2026-12-13/renewal-packet-length-bound/PacketLengthBound.lean) applies to each U in bpaStatesNC. It bounds each of the two word lengths by 2m^(D+K), yielding the table. The sharpness statement concerns D alone.

### Evidence and replay

Use the Lean and Python versions in versions.txt. From this directory, run `bash replay.sh`. The script verifies checksums, regenerates every table in a temporary directory, compares it byte for byte, compiles each module in dependency order, then audits all 66 theorem names. Allow several minutes for kernel reduction, especially K1. No downloads or Mathlib checkout are needed.

* K1 through K4 use `decide +kernel`. K4 represents the entire tail. Each accepted and counts receipt depends only on propext. See audit.log for all receipts and oracle.log for the concrete census. The local verification used individual compile commands and a final combined audit. The shell script collects those steps for a clean rerun.
* The oracle aborts if a concrete carrier exceeds 2,000 states, an interval is indeterminate, a required sign is mixed, a distance is missing or the symbolic fibers disagree with the concrete checks at 4,5,6. No cutoff enters the universal Lean check. Python is a secondary oracle and fixture generator. No Mojo compiler was installed here.
* k1.json through k4.json record [a,b,x,y,z], forward depth, both distances, predecessor and every strict target with its complete list of index pairs at that k. In k4.json each block record has [source,top,bottom,X,Z,lower,upper,slices]. Blocks have [letter,first,lo,hi,shift], affine entries are [slope,intercept] in k, and slices are [n,firstK,target]. Use the interval formula above to recover every index pair at larger k. The JSON is review data. Lean computes its own edges from the generated rows.
* [Upstream replay 52439801056](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/52439801056) succeeded on PR head a1b503acf86fab95332d2667554e9ed013062f84. It predates this independent work. The proposal pin is e430863d5b8e4eab8c6a6903ddf2dbc56a3ad391 and the merge is 413433daa2e151fc7a6637f7c63aaa7e4dcc4ab2.

### Negative controls

Controls.lean checks a mixed-label zero, a tangent margin, an indeterminate polynomial, an omitted target, a false rank, the 4-to-5 edge threshold, both new edges and the histogram. The k=1 discrepancy between 12 and 14 is a concrete failure of replacing labelled coincidence by integral zero.

### Non-claims / remaining gaps

The direct native theorem combining these tables, the real root and the repository's bpaStatesNC under the repository toolchain remains to be compiled. This is a standalone verification package. It makes no machine streaming, verified serializer, unrelated family, independent C4 or issue-closure claim. The original continuation note is preserved under this archive. The repository-level preflight records the integration baseline.
