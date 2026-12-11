# C4 — integral trace cofactor and actual powered periodic counting

Review-only continuation of merged [#700](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/700),
main `33852d3a00901bc28744aa7acf071cdbc1eb7857`.
The next archive [final periodic fork](../c4-final-fork/README.md) supplies
the geometric relation and removes state-word legality as an extra premise.

## Work shown

### Assumptions and hypotheses

Let `S` be the literal ternary length substitution, with positive tile
lengths, nonempty images and expansion `β > 1`. Take a positive power `P`
and an actual finite nonempty `StrictSystem (S.pow P).σ C`. Its two tracks
are noncoincident irreducible balanced words, closed under the actual
zero-return reduction `red`. Irreducibility of the powered rational
characteristic polynomial and `1 < |det M|` for the raw incidence (M)
are explicit. The latter transfers to positive powers. Neither irreducibility
nor nonunit determinant is assumed for the general trace identity itself.

The geometric fixed-count theorem uses the actual length substitution and its
classified fixed-hull points. The algebraic Kronecker conclusion is valid in
any field extension of ℚ, not just a chosen field of complex eigenvalues.

### Derivation / reduction

1. `C4TracePower.roots_pow` uses strong induction on dimension: a nonzero
   eigenfunctional of the dual endomorphism gives a one-dimensional quotient
   and an invariant kernel of strictly smaller dimension. For the map and its
   powers the same kernel is invariant. The quotient has characteristic
   polynomial (X-a), or (X-a^n) for the (n)-th power.
   `KernelCofactor.charpoly_eq_mul_restrict` factors the two polynomials.
   Multiset addition and induction give
   `matrix_roots_pow` and `trace_pow_roots`. There is no diagonalizability
   requirement; dimension zero and (n=0) are included.
2. `integral_kernel_cofactor` invokes the actual
   `ParikhRank.charpoly_dvd_int` and `pc_surjective`, then
   `KernelCofactor.charpoly_eq_mul_kerRestrict`. Monicity of both
   characteristic polynomials gives monicity of the integral quotient;
   cancellation of the nonzero rational incidence factor identifies that
   quotient with the Parikh-kernel characteristic polynomial over ℚ.
3. `cofactor_roots` uses multiset addition under multiplication of
   nonzero polynomials. Consequently, for the monic integral cofactor (f),

   ```text
   χ_N = χ_(M^P) · f,
   sum_{z in roots(f), counted with multiplicity} z^n
        = tr(N^n) − tr(M^(P*n)).
   ```

   Subtraction is in ℂ (or ℝ after taking real parts), not truncated
   subtraction in ℕ. `cofactor_real_trace` indexes the actual multiset
   representative list by positions, preserving repeated or shared roots.
   The already proved `cofactor_disk_of_surplus` and
   `roots_in_closed_disk` therefore apply to a uniform upper bound on
   the real trace surplus for **all** positive powers.
4. `integral_root_neutral` handles zero separately. For a nonzero root in
   an arbitrary rational field extension, take the simple number field
   `AdjoinRoot (minpoly ℚ z)`. Its root is integral over ℤ, and every
   embedding into ℂ gives a root of the original monic integral polynomial,
   hence has norm at most one. The actual pinned Mathlib theorem
   `NumberField.Embeddings.pow_eq_one_of_norm_le_one` gives a positive
   exponent making the generated number-field root a unit root. The map
   into the original field preserves that exponent. It does not require
   the entire original field to embed in ℂ.
5. `powered_incidence` uses `count_iterWord` to identify the actual
   powered incidence with (M^P). The carrier length substitution is
   constructed, with its length the top word's length and its image
   exactly `children strict`. `carrier_incidence` proves the natural
   count matrix is `Nc` of the literal reduction (including repeated
   children); `carrier_edge_charpoly` identifies the precise
   `edgeOp ℚ (children strict)` used by the first-defect wall.
   `powered_cofactor_trace` is the joint statement of these bindings.
6. If a uniform upper-surplus bound held, every root of the literal
   child operator in every rational field extension would be an incidence
   root, zero or a root of unity (`support_of_surplus`).
   `literal_refutes_support` contradicts that support using #700's
   actual least nonzero ordered tensor defect. Therefore

   ```text
   ∀ K : ℝ, ∃ n : ℕ, n > 0,
        tr(N^n) > tr(M^(P*n)) + K.
   ```

   This is unbounded *above*, not a finite sampled surplus.
7. `C4ActualPoweredCounting.actual_periodic_collision` applies the
   actual finite classification and endpoint-corrected `hull_count`.
   The bound from a fixed-point injection is (2b+9), where (b) is
   the number of carrier states. Use the unbounded trace surplus above
   with that bound, so some actual (n)-th carrier fixed set has two
   distinct preimages of one raw (P n)-th fixed tiling.
8. `C4LiteralTrackPlacement` constructs the actual placed tilings: the
   two track lengths agree by balance, all child occurrences are placed
   at the raw lengths, and inflation semiconjugacy follows from exact
   child concatenation, not a posited map. `C4LiteralTrackLegality`
   proves raw legality from actual supertile seeds. Its intermediate
   fork still records pair injectivity and relation as premises; the
   following final-fork archive discharges those premises and derives
   seed legality, rather than silently assuming them here.

### Evidence and replay

Pinned Lean 4.34.0-rc2 (`6a10ac8c22beadecabdbb0919c2b50214762f91d`),
Mathlib `4edb0dbaa3b3cf729d86d1e2f035474d5ae2ac09` and the project's
complete pinned Lake manifest. `mathlib-imports.txt` lists direct
Mathlib imports for preparation of the dependent object cache.

```sh
bash archive/2026-12-08/c4-trace-cofactor/replay-source-bound.sh \
    PINNED_PSCVERIF_PROJECT NEW_EMPTY_OUTPUT
```

This replay checks byte commitments for source and predecessors,
compiles 32 complete canonical modules from source, and rebuilds the
complete selected archive modules. Two exact declaration slices
are used: the abstract quotient/Parikh restriction in `KernelCofactor`
and the exact degree-one/interval homomorphism helper in
`C4DegreeOneBinding`. Those bodies are unchanged; imports and scoping
are narrowed by `prepare-replay.py`. This is an isolated, source-bound
kernel replay, **not** a full proof-bank build or a build of the entire
earlier archive chain. In particular the fixed-point classification,
`ParikhRank`, `StrictSystemCore`, and the actual counting adapter
are compiled in full. No proof body is replaced by an axiom.

The gate expects 95 earlier pure endpoints, 39 #700 strict/analytic
endpoints, the four previously separate actual-counting endpoints,
nine dependency receipts, and 59 new trace/cofactor/count/placement
endpoints. It refuses an error, sorry, missing/duplicate endpoint,
or any axiom outside `propext`, `Classical.choice`, `Quot.sound`.
The fresh combined replay, launched from an empty output directory via
the final-fork gate, completed with exit 0. It accepted every one of
these groups (206 receipt lines, 205 distinct names). The earlier
interrupted initial run, resumed with source-digest rechecks, is
retained separately and is not credited as an uninterrupted run.
Actual fresh inputs, outputs, and axiom receipts are under
`evidence/replay/`. Four predecessor compiler-warning logs contain
trailing spaces in Lean's original diagnostics; they are stored as
losslessly compressed `.log.gz` files, with decompressed digests in
`evidence/raw-warning-logs.sha256`. No warning or receipt text was
trimmed.

| New audit group | Named endpoints |
| --- | ---: |
| Trace powers | 4 |
| Integral cofactor, disk and Kronecker | 10 |
| Powered carrier binding and unbounded surplus | 11 |
| Exact combined powered trace identity | 1 |
| Actual powered periodic count and conditional fork | 2 |
| Literal placements and semiconjugacy | 13 |
| Legal raw track construction | 8 |
| Exact algebraic controls | 10 |
| **Total** | **59** |

### Negative controls

- A non-diagonal two-by-two Jordan block has repeated eigenvalues
  and twice the corresponding power sum; deduplication is false.
- A root shared by incidence and cofactor is retained by multiset
  addition. The explicit scalar/Jordan control also has unbounded
  surplus although the incidence characteristic polynomial divides
  the carrier's.
- The empty cofactor has zero sum, including power zero. Zero is
  neutral by a different disjunct than positive-order roots of unity.
  The root 1/2 of (2X-1) shows why monicity is indispensable.
- The predecessor reducible, unit-resonance, equal-track and redundant
  pair controls retain their original scope. Neutral cofactor is a
  necessary condition for a uniformly bounded surplus, not a proof of
  injectivity. A finite cutoff does not prove the all-power bound.

### Non-claims / remaining gaps

This is the algebra and actual count increment. The sibling
final-fork archive supplies the actual pair and geometric relation
on a nonempty legal subsystem. No assumption about phase detection,
actual stack/interval certificates, stable uniqueness, Twin or ER is
silently removed. No claim about a numerical first period or a census is
made. No general C4 or PSC conclusion, no change to the governed claim
ledger, and no publication or independent human review.
