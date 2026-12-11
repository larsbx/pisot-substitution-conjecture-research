# Raw literal degree-three layer and the determinant sector

**Archived candidate, no governed promotion.** Base `25d3a971170cb02af32b1b82df157fd46a979ce2` (#705). This takes the first step of #705's "Next" line: bind the raw literal first layer to `Lie3`/`Degree3Sector` at degree three, on the actual strict carrier. See the [repository-first receipt](../../../docs/route-preflights/2026-12-10-c4-raw-degree-three.json) and [stop/go note](../../../docs/c4-raw-degree-three-stop-go-2026-12-10.md).

## Work shown

### Assumptions and hypotheses

`h : StrictSystem σ C` over `Fin 3` (finite, nonempty, irreducible balanced noncoincident blocks closed under the actual ordered reduction `red`). For §§1–2 nothing else. For §3: `defectDegree C = 3`, `σ` primitive (`M^k > 0`), `χ_M` irreducible over `ℚ`, and a root `β` of `χ_M` whose other complex roots have modulus `< 1`. The determinant is unrestricted: unit (`±1`) and nonunit both allowed. No swap closure of `C`, no periodic top-track injectivity, no legality of tracks and no geometric relation. `N` is the actual ordered occurrence operator `edgeOp ℚ (children h)`: every red child counted with multiplicity and in order.

### Derivation / reduction

1. **Raw = canonical.** `defect d u v i = (#sublists' of u equal to indexWord i) − (same for v)`; the canonical `Kx u v x = nsub x u − nsub x v` with `nsub x w = w.sublists'.count x` (`nsub_eq_count_sublists'`). Hence `defect_eq_kx`, `defect_ne_zero_iff` (`defect d ≠ 0 ↔ KNe d`) and `lower_iff` (`Lower d` on a pair `↔` no canonical defect below `d`).
2. **Degree identity.** `defectDegree_eq_iff_raw`: for `0 < d`, `defectDegree C = d ↔ Lower d ∧ ∃ p, defect d p ≠ 0`, quantified over *all* states. So #705's `literal_first` degree is the canonical first defect degree.
3. **Kronecker coordinates.** `TensorIndex 3 = Fin 3 × (Fin 3 × (Fin 3 × Unit))`; `vec3` reads the coordinate `abc`, is injective, sends `defect 3 u v` to `Lie3.k3Vec u v` (`vec3_defect`, via `kx_three`), and intertwines `tensorPower M 3` with `Lie3.phi3 M` (`vec3_tensor`; product sums and the trivial `Unit` factor). `wordMatrix σ = (inc σ).map cast` entrywise.
4. **Column sector.** `StrictSystem.deg23_iii` (with `lexNorm`) gives `phi3 M (k3Vec T) = det M · k3Vec T` for every `T ∈ C`; transported by 3, `column_det`: `M^{⊗3} D₃(p) = det M · D₃(p)`.
5. **Operator form.** #705's `rawMap_intertwines` gives `D₃ (N x) = M^{⊗3} D₃ x`; equality on the basis plus 4 gives `rawMap_det`: `D₃ ∘ N = det M · D₃`.
6. **Harmonic coordinates.** Evaluate #705's `ordered_columns` at the index of `w = abc` and cast: `harmonic` states `Σ_{q ∈ children p} K(q)(w) = det(M_ℤ) · K(p)(w)` in `ℤ`, over the actual ordered list.
7. **Rank.** Each `k3Vec T` is `±` the column of its `lexNorm` representative (`repOf_spec`, `k3Vec_swap`), so `vec3 (range D₃) ≤ (range Q₃).map subtype`, whose dimension is `≤ 2` by `deg23_iii`; `vec3` is injective. A nonzero column (from 2) gives `≥ 1`. This is `rank_rawMap`.

### Evidence and replay

`bash replay.sh /abs/pinned/PscVerif /abs/empty-out` (from this directory or the repository root). It checks `source.sha256`, runs the [#705 replay](../../2026-12-08/c4-unit-leading/replay.sh) into `out/u705` and requires its 11 exits and 119 receipts, then rebuilds from pinned source every module of the `PscVerif.StrictSystem` import closure that #705 did not compile completely (`canonical-order.py`; the full `KernelCofactor` and `GaloisOrbit` replace #705's slices in a single object root), compiles `C4RawDegreeThree` and its audit, and checks all 25 `#print axioms` receipts (19 new endpoints, 6 reused) against the standard-axiom whitelist. It then runs `check_controls.py`. The workflow `.github/workflows/c4-raw-degree-three.yml` runs this on the exact PR head.

Local receipt, 2026-12-10 (uncommitted tree on base `25d3a971`, pinned Lean `v4.34.0-rc2`, Mathlib `4edb0dba`, upstream Mathlib cache only): full `replay.sh` into an empty directory: #705 replay 11 exits / 119 receipts (itself rebuilding the 32 complete canonical modules and #702 chain), 26 further canonical modules of the `StrictSystem` closure rebuilt from source (`VERIFIED_CANONICAL_REBUILT 26`), module and audit compiled without messages, `VERIFIED_ENDPOINT_RECEIPTS 25` (standard axioms only; the three `decide +kernel` controls use `propext` alone), independent controls `INDEPENDENT_CONTROLS_OK`; about 11 minutes on four cores. Hosted CI on the committed head is the acceptance receipt; this local run is not a substitute for it.

`python3 check_controls.py` is independent exact arithmetic (scattered counts by dynamic programming, `Fraction` rank): sector dimension 2 for `(01,12,021)` (det `+1`), `(1,02,022)` (det `−1`) and `(011,2,120)` (det `+1`); literal degree-three L0 on every `∼₂` pair of length 2–7 over the three fixtures whose red children are all `∼₂` (5 pairs, a small bounded check); census refusal; lower-degree omission. No new Mojo kernel: no executable census machinery is added, and the Lean proof is the warrant.

### Negative controls

* `census_not_harmonic`: the `∼₂` census state `(011212001, 120011120)` over `011/2/120` (primitive, irreducible Pisot, det `+1`) has `K₃(σu,σv)(001) = 2 ≠ 1 · K₃(u,v)(001) = 0`. The harmonic identity is a genuine constraint, not automatic.
* `k2_pair_not_lower3`: `(01,10)` is Parikh balanced with `K₂ ≠ 0`, so `Lower 3` fails and `defectDegree_eq_iff_raw` refuses degree three.
* Oracle `NON_EQUIV2_CHILDREN`: the `∼₂` pair `(0110,1001)` over `(01,12,021)` has a red child that is not `∼₂`, and literal degree-three L0 fails; `concat_defect`'s `Lower` premise on every child is needed.
* The sector is not empty: dimension 2 for both unit fixtures, so no shuffle-only contradiction is available (as the unit frontier audit anticipated).

### Non-claims / remaining gaps

No exclusion of the two-dimensional determinant sector; no strict-carrier extraction from arbitrary failure; no unit or nonunit rank-two conclusion; no higher rank; degrees `≥ 4` untouched (degree four: `closed_walk_sign`/mixed-sign route; degree five: reciprocal spectrum and odd cofactor). `harmonic` gives an integral eigenvector of `N` at `det M`, which coexists with the Perron length vector at `β`; turning it into a contradiction needs an additional realizability input (literal ancestry, seams or occurrence measure). The scope is primitive irreducible Pisot strict systems over three letters. General C4 and PSC remain open; independent human review has not occurred.
