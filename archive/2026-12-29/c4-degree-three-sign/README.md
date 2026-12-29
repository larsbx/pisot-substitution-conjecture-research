# Degree-three sign rigidity on strict components

**Archived candidate, no governed promotion.** Base `c4ff3ed54f983d24971729b79529dfc5d776cdfa`. This continues the degree-three obligation named by the [raw degree-three archive](../../2026-12-10/c4-raw-degree-three/README.md): the integral `det M`-harmonic coordinates `K₃(·)(abc)` need a realizability input. This step uses the Perron length of the actual carrier as that input. See the [repository-first receipt](../../../docs/route-preflights/2026-12-29-c4-degree-three-sign.json) and [stop/go note](../../../docs/c4-degree-three-sign-stop-go-2026-12-29.md).

## Work shown

### Assumptions and hypotheses

These are the same as for `C4RawDegreeThree`: `StrictSystem σ C` over `Fin 3` with `defectDegree C = 3`, `σ` primitive, `χ_M` irreducible over `ℚ`, and a root `β` whose other complex roots have modulus `< 1`. The determinant is unrestricted. The sign statements hold on a **strict component**: a strict system in which every state reaches every state or its side swap through a nonempty child path. No swap closure, periodic injectivity, track legality or geometric premise is assumed.

### Derivation / reduction

1. **Perron length.** `perron_inc` (through `StrictSystem.deg23_iii`) gives `ℓ > 0` with `ℓ M = r ℓ` and `(r : ℂ) = β`. Put `len(u) = Σ_{a ∈ u} ℓ a`. Then `len(σ a) = r ℓ a` (`len_image`). Through `child_top`, the actual ordered children carry `r` times the length of their parent: `Σ_{q ∈ children p} len(q.top) = r · len(p.top)` (`len_children`). Every top track is nonempty, so `len > 0`.
2. **Harmonic coordinates on pairs.** `harmonic_pairs` restates `C4RawDegreeThree.harmonic` on literal reduction lists: `Σ_{U ∈ red(σT)} K₃(U)(w) = det M · K₃(T)(w)` for every `T ∈ C`. `kx_swap`: `K₃(T.swap) = −K₃(T)`.
3. **`det M < r`** (`det_lt`): `det M = β α γ` (`det_eq_mul_roots`), the other two roots satisfy `‖α‖, ‖γ‖ < 1`, and `r = β > 0`.
4. **Abstract lemmas** for any integral `f` that is `d`-harmonic on `C`:
   - `zero_child`, `zero_transGen`: if `f ≥ 0` on `C`, its zero set is closed under every child path, since a sum of nonnegative terms equal to `d · 0` has every term zero.
   - `le_of_pos`: if `f > 0` on `C`, minimise `f / len` at `p`. Then `d f(p) = Σ f(q) ≥ m Σ len(q) = m r len(p) = r f(p)`, so `r ≤ d`.
   - `eq_zero_of_nonneg` (on a strict component, with `f(T.swap) = −f(T)` and `d < r`): if `f ≥ 0` on `C` then `f = 0` on `C`. Some zero `Z` reaches every `U` or `U.swap`, which forces `f(U) = 0`. If `f` has no zero, `le_of_pos` contradicts `d < r`.
   - `zero_or_both`: applying the previous step to `f` and to `−f`, either `f` vanishes on `C` or it takes both strict signs there.
5. **Consequences.**
   - `sign_rigidity`: on a strict component of first defect degree three, every coordinate `T ↦ K₃(T)(abc)` vanishes identically or takes a strictly positive and a strictly negative value.
   - `exists_both_signs`: some coordinate takes both signs, because `defectDegree = 3` supplies a nonzero `K₃`.
   - `nonneg_vanishes_downstream`: on a strict system, a coordinate that is `≥ 0` on `C` vanishes on the strict component that `exists_strictComponent_reachable` gives below any state.

### Evidence and replay

Run `bash replay.sh /abs/pinned/PscVerif /abs/empty-out`. The script first checks `source.sha256`. It then runs the [December 10 replay](../../2026-12-10/c4-raw-degree-three/replay.sh), which in turn runs the #705 and #702 chains and rebuilds the canonical `StrictSystem` closure from source, and it requires that replay's 25 receipts and its controls. Finally it compiles `C4DegreeThreeSign` and its audit against those fresh objects, and checks all 23 `#print axioms` receipts (18 new endpoints, 5 reused) against the standard-axiom whitelist. `sum_map_neg` and `kx_swap` use `propext` alone. The script ends with `check_controls.py`. The workflow `.github/workflows/c4-degree-three-sign.yml` runs it on the exact PR head.

**Predecessor pin repair.** At this base the replay chain refused before any Lean ran. The December 8 [trace-cofactor](../../2026-12-08/c4-trace-cofactor/README.md) `evidence/predecessors.sha256` pinned the pre-#727 bytes of `proof/PscVerif/PscVerif/Cyclicity.lean` (`a31b77d0…`). The December 14 compatibility change (`3a0a40ef`) altered only proofs and private lemmas in that file. One line now pins the current file. No theorem body changes, and every other pin and expected receipt count is unchanged. The [side-notes ledger](../../../docs/side-notes-ledger.md) records the repair, following the December 15 Cyclicity pin repairs.

Local receipt, 2026-12-29. The tree was byte-identical to the committed sources, recorded base `c4ff3ed`, with pinned Lean `v4.34.0-rc2` and Mathlib `4edb0dba` on four cores. The full `replay.sh` into an empty directory took 10 min 38 s and gave:

- the December 10 replay: `VERIFIED_ENDPOINT_RECEIPTS 25`, `VERIFIED_CANONICAL_REBUILT 26`, with the #705 and #702 chains inside it;
- the module and audit: `LEAN_EXIT 0`;
- `VERIFIED_ENDPOINT_RECEIPTS 23`;
- `INDEPENDENT_CONTROLS_OK`.

Hosted CI on the exact head is the acceptance receipt; this local run is not a substitute for it.

`python3 check_controls.py` is independent exact integer arithmetic, with no randomness and an exhausted budget. It checks every strongly connected child multigraph on at most 3 states with entries `0..2` and constant row sum `r`, so the constant length is `r`-harmonic. That is 564 graphs, and none has a nonzero nonnegative integral `f ≤ 3` with `A f = d f` and `|d| < r`. It also confirms three controls:

- **Sharpness:** a positive solution exists at `d = r`.
- **Connectivity needed:** a reducible graph carries a one-signed solution with `d < r`.
- **Antisymmetry needed:** a graph connected up to swap carries a one-signed solution, at `d = 1 < 2`, that is not swap-antisymmetric.

### Negative controls

* `perron_length_control`: the Perron length is a strictly positive `r`-harmonic function on every strict system. So `d < r` in `le_of_pos` cannot be relaxed to `d ≤ r`. The same holds in the exact oracle.
* The oracle's reducible and up-to-swap examples show that connectivity and swap antisymmetry are each needed for `eq_zero_of_nonneg`.
* The December 10 controls still apply: the census state over `011/2/120` is not `det`-harmonic, and `k2_pair_not_lower3` refuses a pair with `K₂ ≠ 0`.

### Non-claims / remaining gaps

This archive does not exclude the two-dimensional determinant sector. It shows only that its realised coordinates cannot be sign-definite on a strict component. On a swap-closed component this is automatic, so the content is for components that are not swap-closed. The mechanism is the classical Perron–Frobenius fact that a nonnegative eigenvector of an irreducible nonnegative operator belongs to the Perron root, specialised to the literal child lists; no novelty is claimed for it.

The following remain open:

- the occurrence-measure orthogonality `Σ μ(p) K₃(p) = 0`, with `μ` the left Perron vector of the child operator (it needs `μ` on the literal carrier);
- strict-carrier extraction from arbitrary failure;
- any rank-two or higher-rank conclusion;
- the degree-four sign and degree-five cofactor routes.

General C4 and PSC native closure remain open, and independent human review has not occurred.
