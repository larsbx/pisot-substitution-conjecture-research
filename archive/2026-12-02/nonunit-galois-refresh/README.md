# Nonunit Galois tensor and leading refresh candidate

Baseline: main d8caab47856dce6717fbfe1f89801de90345d737 (#679), after H3 graph correspondence (#677). This is archived research, not a proof-bank or governed claim promotion. The independent #678 rectangle repair addresses the two reported compilation errors in #675; this increment does not overwrite that repair. Respect #679's withdrawal of the historical 16502 padded-rectangle count.

## Hypotheses and mathematical derivation

Let M be a rational 3 by 3 matrix with irreducible characteristic polynomial and |det M| > 1. The existing SectorBridge.exists_diagonalization gives three distinct complex roots x,y,z and a diagonalization; det_eq_mul_roots identifies their product with det M.

Suppose x^a y^b z^c = 1, for nonnegative a,b,c with d=a+b+c>0. Apply GaloisOrbit.exists_conj to the rational polynomial X-1. The resulting permutations preserve every such multiplicative relation, for all exponents simultaneously. One permutation sends x to y and another sends x to z. Either one is a 3-cycle (whose square is its inverse), or they are distinct transpositions whose product is a 3-cycle. Both cyclic relations therefore hold: x^c y^a z^b=1 and x^b y^c z^a=1. Multiplying gives (xyz)^d=1, contradicting |det M|>1. Multiplying the exponents by any positive n shows the same obstruction for M^n without requiring irreducibility of the powered matrix.

Diagonalizing the ordered tensor using the tensor powers of the eigenbasis and its inverse gives no fixed vector in positive degree for any positive power of M. This proof uses the existing ternary Galois/diagonalization modules, not a new field-norm construction. It does not require even incidence or Pisot root bounds. The mathematical statement is not asserted here as an accepted Lean result.

In the finite truncated Magnus algebra over Q, a positive letter evaluates to 1+X_a and a negative letter to its finite geometric inverse. For a nonempty reduced signed word with maximal runs a_i^e_i, the coefficient of X_(a_1)...X_(a_r) in degree r equals the product of the nonzero exponents: consecutive run labels differ, so no one run contributes twice to this alternating monomial and every run must contribute once. Hence some positive homogeneous coefficient is nonzero. At the smallest such degree d, conjugation preserves the leading coefficient. Replacing X_a by E(s(a))-1 has zero constant term and degree-one coefficients equal to the incidence column M_(b,a); at degree d each monomial contributes only its degree-one factors, preserving the order of its letters. The resulting leading coefficient is the ordered tensor action. A periodic conjugacy class would yield a nonzero fixed leading coefficient, contradicting the spectral result.

For a branch-normalized seam cycle, all central words are nonempty and alternating signed blocks have different branch labels at each junction. Exterior side padding cancels into conjugacy. The proposed geometric application must still establish the actual word cuts, common positive period and asymptotic/twin hypotheses.

## Candidate code and replay

GaloisTensorDraft.lean and LeadingRefreshDraft.lean are byte-identical to the unpublished continuation drafts. Update (2026-12-05): they were not; neither compiled. Both are repaired without changing the statements of their audited endpoints, and PeriodicConjugacyDraft.lean composes them with the padded-obstruction refresh binding; see the [refresh binding note](../padded-obstruction/refresh-binding.md). Their new separate CI workflow replays them using the full upstream Mathlib cache (the existing GaloisOrbit imports Mathlib). It does not modify or weaken the periodic-partner scoped audit, which forbids a whole-Mathlib cache root. It checks explicit candidate endpoints for the standard axioms only; the files remain outside the governed proof bank even if that replay succeeds.

Independent exact exploratory Python + SymPy controls (not the canonical Mojo implementation) are included for reproducibility. No floating-point tests, random choices or unreported caps. The finite domains are nonempty reduced signed ternary words through length 5, through length 4 for refresh under five explicit morphisms, binary words through length 4 for split recursion, and the eight explicit irreducible nonunit cubics selected in the script, with sorted exponent triples of total degree 1..6 for orbit checks. A failed assertion aborts.

Replay from this directory:

    python3 check_galois_refresh.py
    python3 check_coefficient_recursion.py

Both were executed again locally:
- 4 transitivity choice combinations;
- 4686 reduced words; 9372 conjugation checks; 4680 refresh checks;
- 8 cyclic-root automorphisms; 176 orbit products and 176 nonzero determinants;
- 3844 coefficient comparisons, including 1240 lower-degree and 1364 equal-degree checks; 1344 refresh coefficients.

The remaining prefix-shift and splitting-algebra scripts are dependencies of that replay and preserve earlier auxiliary controls. They are exploratory calibration, not proof of the universal result. No canonical executable theorem-support kernel is introduced. Future production implementation must follow the repository's Mojo-first policy.

## Negative controls and unresolved obligations

Unimodular and reducible incidence, zero degree or zero period, wrong transpose convention, insufficient truncation, and singular refresh (which can annihilate the leading degree). Preserve the corrected #679 padding evidence; the prior historical count is not repeated as evidence.

The candidate code is uncompiled locally (Lean/Lake unavailable). CI must accept before merging. Even acceptance would not supply the signed-run detection theorem in Lean, the signed evaluation-to-refresh binding, the literal hull cycle construction, H4, C4, or the positive-cycle premise from coincidence rank two. The H3 model threshold in #677 remains conditional on its stated presentation/connectivity/nonsingularity hypotheses. The spectral route bypasses Theorem R(4) mathematically, not by declaring its hypotheses satisfied. No unconditional nonunit rank-two, unimodular, higher-rank, universal ternary or universal PSC closure is claimed.
