# C4 — literal strict reduction and periodic top-track obstruction

**39 new named isolated Lean endpoint receipts, all successful with only
standard axioms.** This continues the merged literal-interval closure
(#699, main commit `69baf6795ab0dc3bd77e342820bc142b4f38522f`)
and the accompanying physical-witness construction (23 receipts).
The actual fixed-hull adapter, the integral cofactor-to-spectrum binding
and geometric pair realization remain distinct gates. This is an archive
candidate, not a governed C4 promotion.

## Work shown

### Assumptions and hypotheses

- Ternary literal substitution `σ : Fin 3 → List (Fin 3)`, rational
  column incidence `M = wordMatrix σ`, irreducible cubic characteristic
  polynomial and nonunit determinant `1 < |det M|`.
- A finite carrier with two literal word maps and one ordered child list
  per state. The two child concatenations equal the substituted tracks,
  the tracks have equal counts of every raw letter, and at least one
  state has distinct tracks. These are the exact premises of
  `C4StrictLeadingDefect.first_defect`.
- For the literal specialization they are supplied by the *actual*
  `Psc.StrictSystem.StrictSystem σ C` and the zero-return reduction
  `red`, not arbitrary child occurrence numbers.
- The finite counting theorem concerns finite fixed-point sets, an
  injective track map, and the exact endpoint-corrected counts for the two
  substitutions. The power-sum result is independent of the alphabet,
  assumes a finite complex multiset indexed with multiplicities, and
  uses only upper bounds on the real parts of all positive power sums.
- In the powered carrier TT application, use the substitution
  `τ = σ^P`, `P>0`. Keep the irreducibility of its incidence, the literal
  incidence-power identification, and the powered geometric
  semiconjugacy visible. Counting does not itself need irreducibility,
  primitivity or odd determinant. The proposed actual-hull adapter uses
  the existing expanding length-substitution/classification interface.

### Derivation / reduction

**Construct, do not postulate, a first defect.** Start a raw letter
label at `1 + e_a` in ordered degree-one truncation. The actual raw
word's incidence is the linear degree-one sum. The previously verified
all-degree nonunit norm separation gives coprimality of the raw
incidence characteristic polynomial with every complete ordered tensor
degree at least two. The previous lift tower therefore constructs
coherent constant-one labels `G_n(a)` in every finite truncation,
commuting with literal ordered substitution products. No arbitrary
Magnus-label choice or new word-separation hypothesis is introduced.

Represent each finite label by a polynomial. Its linear part is the
actual generator; its deviation from `1+e_a` starts in degree two.
The exact predecessor word-separation theorem distinguishes any two
different finite words at a sufficiently large finite truncation.
Balance gives equality of degree-one products for every carrier state.
Choose the first truncation at which *any* state's left and right
products differ, by the least natural number principle. Thus the first
visible degree d is at least two and every state agrees in all lower
degrees. The truncation kernel gives unique columns δ(c) in the full
ordered degree-d tensor coordinates. At least one is nonzero.

The top ideal is square-zero and multiplication by a constant-one
product is the identity on that ideal, on either side. Consequently,
the difference between the two child products is exactly the sum of
the children's δ columns with their original ordered occurrences.
Substitution equivariance and the already-verified tensor action on
the top layer yield

```text
Σ_{c' in children(c)} δ(c') = M^{⊗d} δ(c).
Q(e_c) = δ(c).
Q B = M^{⊗d} Q,     Q ≠ 0,     d ≥ 2,
```

where B is the rational column child-count operator. No restriction to
the exterior-square, Lie sector, low-degree defect census, or
diagonalizable B enters this proof. Applying the existing strict
spectral wall gives `strict_refutes_support`: B cannot have all of
its characteristic roots in the incidence-root set, zero and roots
of unity, uniformly over rational field extensions.

**Bind actual literal children.** Restrict
`red (subst σ p.top) (subst σ p.bottom)` to the subtype of members of C.
Closure of the actual strict system proves the restriction's membership.
`children_literal` erases to the exact ordered list, and `red_top` and
`red_bot` prove the required two concatenation equalities. Balance and
noncoincidence come from the strict system itself. Nonempty images and
nonempty blocks give nonempty child lists. The theorem
`literal_first_defect` now constructs Q from the actual literal system
without an assumed coefficient identity. `literal_refutes_support`
and `literal_not_injective_of_TT` give the exact obstruction/remaining
top-track implication. This is a new formal construction of the
previously reviewed first-defect mechanism, not a novelty claim for
the mathematical identity.

**Finite counting.** For a finite alphabet of size b, write the actual
endpoint-corrected fixed count as

```text
F + L + R = tr + S,     L,R ≤ b,     S ≤ b².
```

Nonnegativity gives `tr ≤ F + 2b` and `F ≤ tr + b²`.
For the carrier with b letters and raw alphabet with d letters,
an injection of the carrier fixed set into the corresponding raw
fixed set therefore implies

```text
tr(N^n) ≤ tr(M^(P*n)) + 2b + d².
```

This is one-sided and does not assume surjectivity or equivalent
period names. For ternary raw substitutions the constant is 2b+9.
A strict surplus beyond that constant forces failure of injectivity.
If the actual ordered pair (top,bottom) recovers its carrier point
injectively and each pair satisfies the required relation, a collision
of tops yields genuinely different bottoms. Conversely, uniqueness
of related bottoms implies injectivity of the top map. The proof
does not infer a stable relation from common periodicity.

`C4ActualPeriodicCounting` is the full source adapter proposal using
the existing actual `PeriodicPartnerFixedPointClassification.hull_count`
and `classify`, not a numerical fixed-word estimate. It applies the
finite bounds using the actual finite seed classification, and
`fixedTrack` sends a fixed point of the carrier's n-th inflation to
a fixed point of the raw P*n-th inflation via semiconjugacy. Four
separate requested audit endpoints are intentionally not included in
the 39 local receipts.

**Finish the analytic part of TT.** A finite family of unit complex
numbers has arbitrarily late common positive power returns whose real
parts are at least 1/2. To construct one after m, assign both real and
imaginary coordinates of every m*k-th power to five half-unit floor
bins in [-1,1]. There are finitely many assignments; pigeonhole gives
two different nonnegative k's in one assignment. Their positive
difference times m is at least m. The squared distance between the
two powers is less than 1/2; multiplication by the earlier conjugate
makes their difference of exponents a unit power with real part
greater than 3/4, hence at least 1/2. This proof uses Archimedean
real arithmetic and squared moduli, not angles or an unproved
simultaneous approximation statement.

For arbitrary z_i suppose `R=max_i normSq(z_i)>1`. Set
`w_i=z_i²/R`. Then `normSq(w_i)≤1`, with at least one equality.
For k roots counted with multiplicity, choose ε=1/(4k). The tail of
every nonmaximal w_i eventually has `normSq(w_i^n)≤ε²`, so real part
at least -ε. Pick a common positive phase return after all those
thresholds and after R^n exceeds four times the desired real upper
bound (or zero if it is negative). At least one maximal term is at
least 1/2, each other term at least -ε, so the real sum of normalized
terms is at least 1/4. Multiplying by R^n shows the even real power
sum of the z_i exceeds the proposed bound. Therefore:

```text
∀ n > 0, Σ_i Re(z_i^n) ≤ K   ⇒   ∀ i, normSq(z_i) ≤ 1.
```

`roots_in_closed_disk` proves this in Lean. `cofactor_disk_of_surplus`
binds it to trace subtraction *once* the complete multiplicity-aware
root-multiset trace identity is supplied. This is a proof of the
analytic portion of the earlier Lemma K without a real-power-sum
symmetry assumption and without diagonalizability.

**Integral cofactor conclusion and its remaining binding.** In the
reviewed TT derivation, the full-rank Parikh map for τ gives
`χ_N=χ_{M^P} f` with monic integral f. Over the complex numbers,
the trace of an n-th power equals the sum of the n-th powers of
characteristic roots counted with algebraic multiplicity (triangular
form suffices). Thus the root multiset of f has the real power sums
equal to the above trace difference; the just-proved theorem places
its roots in the closed unit disk. By classical Kronecker, each
nonzero algebraic-integer root of f is a root of unity, since its
minimal-polynomial conjugates are all roots of f. The pinned Mathlib
source for this last implication is
`NumberField.Embeddings.pow_eq_one_of_norm_le_one` in
`Mathlib/NumberTheory/NumberField/InfinitePlace/Embeddings.lean`.
The source `Psc.ParikhRank.charpoly_dvd_int` and
`Psc.KernelCofactor` already provide integral factorization machinery.
This paragraph is the written remaining composition, not a
newly audited Lean proof of either the actual trace identity or
the Kronecker adapter. That composition must bind the literal
child-count operator and the same powered incidence, including
multiplicities and field extensions, rather than assuming the
statement called TT. With that composition and the genuine actual
ordered-pair realization, the spectral contradiction forces a
periodic top-track collision and the fork gate produces two partners.

### Evidence and replay

Pinned Lean 4.34.0-rc2 commit
`6a10ac8c22beadecabdbb0919c2b50214762f91d`, Mathlib
`4edb0dbaa3b3cf729d86d1e2f035474d5ae2ac09`.

| Isolated source group | Accepted named endpoints |
| --- | ---: |
| Strict leading defect | 17 |
| Actual literal strict-system reductions | 7 |
| Periodic counting / fork | 6 |
| One-sided power sums / cofactor disk | 9 |
| **Total** | **39** |

Every group exited 0 with complete axiom receipts, all using only
`propext`, `Classical.choice`, `Quot.sound` or no axioms. Original
warning text is preserved. The first two groups import verified
pure predecessors and contain exact source slices of the existing
degree-one/interval-ring, balanced word, literal reduction and
strict-system declarations. The third is the actual independent
finite counting source body. The fourth is the entire analytic
source plus its audit. No proof stubs or assumed predecessor
identities are substituted into these groups. Generated inputs
are byte-compared against the locally successful source inputs;
source, predecessor, generated and receipt hashes are supplied.

```sh
archive/2026-12-07/c4-strict-leading-defect/replay-isolated.sh PINNED_PROJECT FRESH_OUTPUT
archive/2026-12-07/c4-strict-leading-defect/replay-full.sh PINNED_PROJECT FRESH_OUTPUT
```

The isolated script rebuilds the preceding 95-endpoint pure gate,
checks exact generated-input hashes, and refuses any Lean error,
nonstandard axiom, or missing receipt. The full script requires
the full actual physical/literal/stack predecessor gates and then
compiles all five complete source modules, including the four
pending actual counting endpoints. It is provided for reproduction,
not claimed to have passed locally. No new executable mathematical
kernel or census is introduced; the Python scripts only reproduce
verbatim proof-source groups, consistent with the Mojo-first policy.

### Negative controls

- Equal tracks give zero leading columns: `equal_track_columns_zero`.
  A noncoincident state is essential.
- The prior unit-determinant resonance control and the prior
  singleton-collar and rational-coordinate refusals are retained;
  the result does not extend the nonunit all-degree wall to units.
- A two-element carrier parametrization of one ordered pair gives
  a top collision but no two different partners:
  `redundant_pair_control`. Injective pair recovery cannot be dropped.
- The written TT converse is false in the earlier reviewed reducible
  controls; neutral cofactor is a necessary implication of injectivity,
  not an equivalence. See the original TT note; no new experimental
  claim is made for a strict PIP3 counterexample.
- A finite cutoff or a bound along an arbitrary selected subsequence
  cannot certify the analytic conclusion. The stated theorem assumes
  all positive powers; its proof in fact shows that a bound on all
  positive even powers suffices. No finite numerics are used to
  declare a root neutral.

### Non-claims / remaining gaps

The analytic (closed disk) and finite literal first-defect/counting
proofs are mechanically checked at their exact interfaces. There is
no fresh full actual-hull compilation: resource pressure after
restoring the large dependency cache blocked that gate in the prior
increment. The source-bound actual fixed-point adapter and the
physical witness adapter have not received full-module receipts.
The trace-power integral cofactor and Kronecker composition,
powered substitution identification, injective recovery of the
derived carrier from the two actual tracks and their common-fibre /
stable-disjoint relation still require source binding. The generic
eigenphase-detection theorem is now on main via #698, but its final
actual-stack consumers still require a successful source-bound replay
(see the physical-witness archive's reconciliation note). Twin/ER and unit/higher-rank
cases remain open. No new governed C4, BH, A1′ or PSC conclusion.
