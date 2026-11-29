# Beta-numeration obligations in Lean (2026-11-27)

Status: Lean formalization of the proof obligations listed under "PSC application" in the [research route](beta-numeration-research-route-2026-11-27.md), together with the uniqueness classification, the golden multiplicity boundary, the golden block coding and the mathematical rows BC1–BC3 of the upstream carry contract. Acceptance is the focused gate `tools/check_beta_numeration.sh` (workflow `beta-numeration-lean.yml`) plus the unchanged full proof-bank audit. No PSC claim, ledger entry, vendor pin or theorem status changes. Independent human review pending. No novelty is claimed: every mathematical statement here is a specialization of known results.

## Imported input

Adamczewski–Bugeaud, *Dynamics for β-shifts and some Diophantine approximation problems*, ETDS 27 (2007), Corollary 1: for a Pisot or Salem base `β` and algebraic `α ∈ [0,1]`, the complexity of the Rényi `β`-expansion of `α` is bounded or has `liminf p(n)/n = +∞`. It enters as the `Prop` `Psc.BetaNumeration.ABCorollary1` (restricted to Pisot bases), a hypothesis of the transcendence theorems, never an axiom. The audit rejects any axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

## Modules and endpoints

| Module | Endpoint | Content |
| --- | --- | --- |
| `WordComplexity` | `eventuallyPeriodic_of_complexity_succ_le`, `succ_le_complexity` | Morse–Hedlund direction used: not eventually periodic ⇒ `p(n) ≥ n+1` |
| | `complexity_comp`, `EventuallyPeriodic.of_comp` | injective letter codings preserve complexity and reflect eventual periodicity |
| | `window_flatten` | a short window of `w₀w₁⋯` lies in some `w_t w_{t+1}` |
| `BetaNumeration` | `renyiExpansion_value` | greedy binding: a stream whose tail values are all `< 1` is the Rényi expansion of its value |
| | `isUnique_of_tails` | uniqueness criterion (sufficient direction), quantified over all bounded streams |
| | `transcendental_of_greedy` | greedy + not eventually periodic + `p(n) ≤ Cn` infinitely often ⇒ transcendental, given `ABCorollary1` |
| `BetaMetallic` | `beta_sq`, `top_sub_one`, `isPisot`, `beta_one` | `β_m² = mβ_m + 1`, `m/(β_m−1) − 1 = β_m⁻¹`, Pisot via conjugate `−β_m⁻¹`, `β_1 = φ` |
| | `isUnique_of_low`, `isUnique_interior` | for `m ≥ 2`: `0^∞`, every `0^r B^ℕ` and every `B^ℕ` (`B = {1,…,m−1}`) is uniquely represented |
| | `interior_value_mem`, `interior_renyi` | interior values lie in `(β⁻¹, 1)` and interior streams are greedy |
| `C4FamilyFixedWord` | `fixedWord_eq`, `block_eq` | the fixed word of `σ_k²` from `0`, bound to the literal iterates `τʲ(0)` |
| | `not_eventuallyPeriodic` | for `k ≥ 1` |
| | `frequently_linear` | `p(n) ≤ 12(k²+2k+4)n` for infinitely many `n` |
| `C4FamilyBetaTranscendence` | `xi_isUnique`, `xi_mem`, `renyi_xi` | `ξ_{k,m}` for `k ≥ 1`, `m ≥ 4`: unique expansion, value in `(β⁻¹,1)`, greedy |
| | `xi_transcendental` | `ABCorollary1 → Transcendental ℚ ξ_{k,m}` |
| `BetaRepresentation` | `eq_zero_of_expanding` | a bounded sequence multiplied by `β > 1` at every step is zero; replaces limits throughout |
| | `exists_value_eq` | for `1 < β ≤ m+1` every `x ∈ [0, m/(β−1)]` is a `{0,…,m}` value (capped greedy) |
| | `isUnique_iff_tails` | the uniqueness criterion, both directions |
| | `IsUnique.reflect`, `not_countable_nat_bool` | reflection `d ↦ m − d` preserves uniqueness; diagonal argument |
| `BetaMetallicClassification` | `isUnique_iff_classified` | for `m ≥ 1`: unique iff `0^∞`, `m^∞`, `0^r B^ℕ` or `m^r B^ℕ` |
| | `isUnique_golden_iff` | at `m = 1` only `0^∞` and `1^∞` |
| | `univoque_one`, `univoque_two_countable`, `univoque_not_countable` | unique values in `[0,1)`: `{0}` at `m = 1`, countable at `m = 2`, uncountable for `m ≥ 3` |
| `BetaCarry` | `value_eq_iff` | contract BC1: equal infinite values iff every carry lies in the seven-state carrier |
| | `finite_value_eq_iff` | BC2: zero-padded words, carrier up to `n` plus terminal zero |
| | `collision_iff`, `isUnique_iff_carrier` | BC3: distinct equal-value streams iff infinite acceptance plus sticky divergence |
| | `finite_collision`, `infinite_collision`, `prefix_acceptance_insufficient` | controls: `100 = 0m1`; `10^∞ = (0m)^∞` with the carry never returning to zero; a carrier prefix of any length does not decide equality |
| `BetaGoldenMultiplicity` | `countable_iff` | Sidorov–Vershik: on `[0, φ]`, countably many expansions iff `x ∈ ℤ[φ]` |
| | `sdig_injective`, `not_countable_of_not_inZPhi` | off `ℤ[φ]`, an explicit injection `(ℕ → Bool) → Expansions x` |
| | `inS7_of_bounds`, `eventuallyPeriodic_of_val` | on `ℤ[φ]`, tails eventually in seven states; every expansion eventually periodic with period ≤ 2 |
| | `infinite_of_mem` | every `x ∈ (0, φ)` has infinitely many expansions |
| `C4FamilyGoldenCoding` | `sparse_value_le`, `renyi_goldenXi` | a `{0,1}` stream with each `1` followed by `00` has value `≤ φ/2`; the coding of the fixed word is greedy at `φ` |
| | `goldenDigits_not_eventuallyPeriodic`, `goldenDigits_frequently_linear` | aperiodicity and `p(n) ≤ Cn` infinitely often transfer (`p_u(4n) ≤ 4 p_w(n+1)`) |
| | `goldenXi_transcendental`, `goldenXi_expansions_not_countable` | given `ABCorollary1`: `ζ_k` transcendental, with continuum many golden expansions |
| | `goldenXi_not_isUnique` | unconditional: the coding is not the unique golden expansion |

## How the two word-level obligations are discharged

**Aperiodicity** uses no frequency limit. If the fixed word were eventually periodic with period `p`, the discrepancy `p·|u_{[0,N)}|_a − N c_a` would take finitely many values. Along `N = |τʲ(0)|` the Parikh vectors are columns `A^j e₀` of `A = M_σ²`, and `A³ = (k²+4)A² + (4k−4)A + 4` is checked entrywise (`charpoly_identity`). Pigeonhole on consecutive triples makes the difference vectors `A^t v` parallel to the period vector `c`. Either `v = 0`, so two prefix lengths coincide against strict growth, or `A v = μ v` with `μ ∈ ℚ`, a rational root of `x³ − (k²+4)x² − (4k−4)x − 4`; the rational-root theorem leaves `±1, ±2, ±4`, and each value is a nonzero polynomial in `k ≥ 1` (`no_rational_root`).

**Linear complexity** is only needed along a subsequence, because Corollary 1's alternative is `liminf p(n)/n = ∞`. At `n = min_a |τ^{j+1}(a)|` each factor lies across two consecutive blocks `τ^{j+1}(a) τ^{j+1}(b)` of a long prefix, and `max_a |τ^{j+1}(a)| ≤ (k²+2k+4) n` because every letter occurs in every `τ(a)` (`len_le`).

**Greedy admissibility** at `β_m` needs no separate argument: every tail of a stream with digits `≤ m−1` has value `≤ (m−1)/(β_m−1) < 1` (`value_lt_one_of_low`), which is exactly the condition of `renyiExpansion_value`. Uniqueness implies the same through representability, but that direction is not needed here.

## How the remaining gaps were closed

**Necessity and classification.** Representability (`exists_value_eq`) turns a violated tail inequality into a second expansion, so the criterion is an equivalence. With `m/(β_m−1) − 1 = β_m⁻¹`, a positive digit is never followed by `0` and, by reflection, a digit below `m` is never followed by `m`; so endpoint digits form an initial constant run, which gives the four classified shapes.

**Carry contract.** The carry satisfies `re cₙ + (tail difference) = βⁿ (value difference)`. Sufficiency: both terms are bounded, so `eq_zero_of_expanding` forces equal values. Necessity: `|cₙ| ≤ 1 + β⁻¹` together with the strict conjugate bound `|c'ₙ| < β + 1` leaves exactly the seven states.

**Golden multiplicity.** Off `ℤ[φ]` the orbit `y ↦ φy − d` never meets `0, φ⁻¹, 1, φ`, so it returns infinitely often to the switch region `[φ⁻¹, 1]`, where the `k`-th visit reads bit `k`. On `ℤ[φ]` the conjugate of the tail contracts by `φ − 1`, which leaves seven tail states whose transitions end in `0^∞`, `1^∞` or `(10)^∞`.

**Golden coding.** Pointwise domination fails: the offset-1 dominating tail `(1100)^∞` exceeds `1`. The argument used instead runs on the excess `E = value − φ/2`. A step on `0` gives `E′ ≥ φE`, and a step on `100` gives `E‴ = φ³E` exactly, so a positive excess would grow without bound, which is impossible since `E ≤ φ/2`. Hence every tail is `≤ φ/2 < 1`.

## Not formalized here

- Corollary 1 itself (Schmidt's Subspace Theorem); it stays the hypothesis `ABCorollary1`.
- The upstream Mojo kernel, oracle, graph-witness and receipt rows of the carry contract (BC4–BC10). They are executable work in `larsbx/finite-math-kernels`, not Lean obligations here.
