# Research repository register after stationary PSC closure (2026-12-12)

**Decision:** organize the next questions as six research programmes, with named potential repositories and explicit handoff gates. This is a portfolio register, not a new theorem, an issue-closure claim, a new repository-creation request, or a replacement for the [live P0–P2 obligations](psc-post-stationary-obligations-2026-12-12.md).

Baseline: PSC `5c0212065a09741529cd8c1d6b4d6f6e497bbf83` (merged #714). The [external closure audit](psc-external-closure-2026-12-12.md) accepts the Liu–Liu/PaperLib stationary irreducible Pisot theorem for all finite alphabets, including nonunits, as an imported externally machine-verified result; native placed-hull correspondence, constructive certificates and independent specialist review remain distinct. [Best–Peres](best-peres-2026-12-11-audit.md) supplies an independent quantitative route with explicit literature inputs (five in its spectral endpoint, four in its quantitative endpoint). Do not transfer the standard-only Liu–Liu axiom evidence to that route.

## 1. Research repository names and ownership

Names are under `larsbx`. **Existing** denotes an inspected existing repository; **proposed** denotes a possible future extraction/name, not an active or created repository. The shorter proposed S-adic name is reconciled with the already-existing canonical repository. A missing exact-name lookup is not proof of global name availability. The existing S-adic main was inspected at `01ea5420be119cefcf89a28b8f2ff2a5d5bfe0aa`, and the related tiling, finite-kernels and presentation repositories are existing projects, not new names.

| Programme | Proposed or canonical repository | State | Initial scope and home |
| --- | --- | --- | --- |
| A: quantitative coincidence | `pisot-coincidence-theory` | Proposed | Sharp tagged mismatch exponents, effective first hits and bounds; begin in PSC P1. |
| A | `pisot-defect-dynamics` | Proposed | Ordered leading defects, recurrent strict carriers and seam transport; PSC P2.1/P2.3. |
| A | `pisot-certificate-theory` | Proposed | Producer/consumer semantics, minimal witnesses, exact verification; PSC P1.4 using finite-math-kernels. |
| B: nonstationary | [`s-adic-pisot-conjecture-research`](https://github.com/larsbx/s-adic-pisot-conjecture-research) | Existing | Canonical name; do not create the proposed shorter duplicate `s-adic-pisot-research`. PSC P2.4. |
| C: homological | `homological-pisot-research` | Proposed | Homological Pisot and coincidence-rank conjectures; PSC P2.2 and existing rank/cohomology routes. |
| D: spatial substitution | `pisot-family-tilings` | Proposed | Higher-dimensional pure-point conjectures; coordinate with existing tiling-theory-research before extraction. |
| E: internal geometry | `rauzy-fractal-research` | Proposed | Exact window boundary graphs, topology, tile multiplicity and exceptional fibres; start with actual PSC geometry. |
| E | `adelic-tiling-research` | Proposed | Nonunit representation spaces and finite-place coverage; start with PSC nonunit geometry. |
| F: rigidity and classification | `substitution-rigidity` | Proposed | Literal-order-sensitive invariants and topological classification, starting from #713. |
| D | `substitution-diffraction` | Proposed | Exact Bragg intensities, correlation and approximation bounds; distinguish mathematical diffraction from instrumentation. |
| E | `pisot-numeration-research` | Proposed | Arithmetic coding, greedy finiteness and rational periodicity; reuse existing PSC beta-numeration and finite-math-kernels. |
| B | `multidimensional-continued-fractions` | Proposed | Pisot cocycles, periodic-point applicability and Diophantine recurrence; first work in S-adic research. |
| B | `bounded-remainder-research` | Proposed | Torus coding discrepancy and quantitative bounds; first work in S-adic research. |
| C/F | `substitution-dimension-groups` | Proposed | Ordered dimension groups, cohomology and Bratteli–Vershik invariants; start from PSC and S-adic correspondences. |
| B/F | `symbolic-renormalization-theory` | Proposed | Nonstationary renormalization and classification, with compatible literal towers. |
| D/F | `quasicrystal-rigidity` | Proposed | Structural invariants, exceptional fibres and aperiodic classification; coordinate with tiling-theory-research. |
| A | `exact-coincidence-automata` | Proposed | Literal-state carrier minimization and certificate interchange; do not duplicate the shared exact kernels. |

### Existing adjacent repositories

| Repository | Role |
| --- | --- |
| [`pisot-substitution-conjecture-research`](https://github.com/larsbx/pisot-substitution-conjecture-research) | Owns the stationary source audit, original constructive witness programme, C4/H4 and source-bound family proofs. |
| [`finite-math-kernels`](https://github.com/larsbx/finite-math-kernels) | Shared exact arithmetic, linear algebra, graph and automata primitives, substitution dynamics and certificate infrastructure. Reuse and pin rather than copy. |
| [`tiling-theory-research`](https://github.com/larsbx/tiling-theory-research) | Existing spatial/aperiodic tiling research; coordinate higher-dimensional overlap and quasicrystal work here first. |
| [`golden-ratio-normality-research`](https://github.com/larsbx/golden-ratio-normality-research) | Adjacent numeration problem; do not infer digit normality from pure discrete spectrum or expansion uniqueness. |
| [`pisot-vijayaraghavan-problem-research`](https://github.com/larsbx/pisot-vijayaraghavan-problem-research) | Separate Pisot algebraicity problem, not a consequence of PSC. Share appropriate exact number-theoretic lemmas only. |
| [`fibonacci-hamiltonian-research`](https://github.com/larsbx/fibonacci-hamiltonian-research) | Potential spectral-operator connection; diffraction and Schrödinger spectra are different objects. |
| [`math-vizops`](https://github.com/larsbx/math-vizops), [`pro-site`](https://github.com/larsbx/pro-site) | Visual and pedagogical presentation of source-owned results, no independent theorem-status authority. |

## 2. Mathematical scope of each programme

### A. Quantify coincidence, rather than reprove its existence

**First target (conditional exact rate):** for a fixed substitution and a finite literal strict-overlap presentation, let $B$ be a nonnegative occurrence-count matrix, $x$ the initial nonnegative count row and $h$ a strictly positive column of overlap lengths. Prove the actual mismatch mass satisfies $L_n=xB^nh$, with no omission or duplicate counting. Then the limsup of $L_n^{1/n}$ is the spectral radius of the submatrix reachable from positive entries of $x$, by finite nonnegative-matrix theory; the nilpotent/empty case has rate zero. For nonzero radius the normalized rate is $\rho(B)/\lambda$ on this reachable submatrix; where $\rho(B)<\lambda$, the corresponding logarithmic gap is $1-\log_\lambda\rho(B)$. This is a conditional derivation, not a new universal literal-support theorem or a claim that all recurrent defects survive.

Reuse [the #712 producer](best-peres-executable-contraction-2026-12-12.md), [rank binding](best-peres-rank-binding-2026-12-12.md) and [#714 cubic field binding](best-peres-field-binding-2026-12-12.md). The next concrete native gate is serialized-certificate reflection of actual root, row/mass and support/occurrence data. Complete support and valid first-hit paths precede any exact rate claim. Test boundary-only intersection, wrong index, forged multiplicity, omitted support, closed strict cycles and both valid and invalid empty carriers.

**Research questions:** can the exponent and witness size be bounded effectively in terms of alphabet degree, rule length, algebraic height and Pisot gap? How does the sharp rate vary under literal reorderings with the same incidence matrix? Can the tagged-swap estimate be extended to power-saving edit diameter over arbitrary legal words? The latter needs a separate decomposition/balance/transport proof; do not confuse the two distances. Compare Best–Peres' [substitution edit-diameter study](https://arxiv.org/abs/2501.00440) and [rotation edit-exponent study](https://arxiv.org/abs/2608.11763). Formalize the finite block-contraction and rate lemmas first, with exact arithmetic even where a real-valued mathematical conclusion is stated.

### B. Extend to nonstationary S-adic directives

**Derived literature route:** Berthé–Steiner–Thuswaldner's [multidimensional continued fractions theorem, Theorems 3.1 and 3.5](https://ems.press/content/serial-article-files/32989) assumes a Pisot cocycle, a positive-range periodic Pisot directive with pure discrete spectrum, and additional measure/realization hypotheses. If the periodic block is an eligible irreducible Pisot substitution, stationary PSC supplies its spectral premise. This does not establish the other hypotheses, an everywhere result, or the existence of a suitable periodic point. Their [2019 S-adic paper](https://doi.org/10.5802/aif.3273) sets out the wider recurrent, primitive, algebraically irreducible, balanced unimodular directive question and geometric coincidence criteria.

**Next research target:** construct nonstationary, literal, compatible weighted defect operators; prove blockwise non-expansion and contractive windows at controlled gaps, with valid changing length vectors. A negative second Lyapunov exponent alone does not prove such mass loss or a pointwise bound. The existing S-adic [#22](https://github.com/larsbx/s-adic-pisot-conjecture-research/pull/22) refutes a universal fixed-depth common-position transfer even in a balanced binary regime; [#21](https://github.com/larsbx/s-adic-pisot-conjecture-research/pull/21) and [#24](https://github.com/larsbx/s-adic-pisot-conjecture-research/pull/24) study scoped concatenation/block constructors, not the unrestricted conjecture. Retain exact-source controls and the [#25](https://github.com/larsbx/s-adic-pisot-conjecture-research/pull/25) verification remediation. Seek variable-window quantitative bounds, exact coincidence and discrepancy for AR/Brun and further continued-fraction families. Move these results back to bounded-remainder and toral coding questions only after the partition and recurrence correspondence.

### C. Homological Pisot and coincidence rank

For a primitive Pisot tiling suspension, write $d=[\mathbb Q(\lambda):\mathbb Q]$. Homological Pisot requires $\dim_{\mathbb Q}\check H^1=d$, not incidence-matrix irreducibility. The homological Pisot conjecture asks for pure discrete spectrum in the **unit** case. The original [Barge–Bruin–Jones–Sadun paper](https://arxiv.org/abs/1001.2027) conjectured that coincidence rank divides a power of the absolute norm; the [2015 survey, Conjectures 4.4–4.5](https://www.irif.fr/~berthe/Articles/AkiyamaBargeBertheLeeSiegel.pdf) gives the stronger divisibility-by-norm formulation. [Barge's factors paper](https://arxiv.org/abs/1301.7094) proves constraints including the coincidence-rank-two case and degree one; nonunit rank-three examples in the original paper preclude blanket homological pure discreteness.

**Research target:** descend the Best–Peres cycle-annihilator obstruction from a literal alphabet to actual pattern-equivariant cohomology modulo coboundaries; identify whether the frequency trace can replace rational independence of letter frequencies, and establish arithmetic norm control for the nonunit covering degree. This is a proposed mechanism, not a proof. Reuse [coincidence-rank import audit](coincidence-rank-imports-literature-gate-2026-10-04.md), C4/H4 and actual hull identification; include reducible presentations and nonunit finite-place controls. The stationary result does not settle this conjecture.

### D. Higher-dimensional tilings and diffraction

The [Akiyama–Barge–Berthé–Lee–Siegel survey, §7](https://www.irif.fr/~berthe/Articles/AkiyamaBargeBertheLeeSiegel.pdf) states spatial conjectures (7.6 irreducible primitive FLC, 7.9 homological unimodular, 7.10 hyperbolic inflation semiconjugacy). [Lee–Solomyak](https://doi.org/10.3934/dcds.2012.32.935) relate a Pisot-family expansion to the Meyer property and a relatively dense discrete spectral component under explicit diagonalizability/conjugacy multiplicity hypotheses; this is not pure discrete spectrum. Akiyama–Lee already give an overlap-coincidence decision method under appropriate hypotheses. **Next target:** transfer literal overlap/cellular-chain cancellation to the appropriate spatial carriers and establish a strict residual spectral gap under one precise conjecture's hypotheses; reject mere face/vertex contacts and counterexamples from nonfaithful colour extensions.

For translation-bounded measure dynamical systems, [Baake–Lenz](https://arxiv.org/abs/math/0302061) relate pure point dynamics and pure point diffraction. That enables a direct spectral-to-diffraction corollary after constructing the relevant equivariant measure factor; it does not give every intensity or quantitative convergence. Investigate exact autocorrelation recursion, Bragg intensities, convergence and distinguishing homometric patterns. Begin with known one-dimensional and existing spatial examples, then prove any required factor and pair-correlation transfer.

### E. Rauzy geometry, adeles and numeration

[Minervino–Thuswaldner, Conjecture 9.3](https://arxiv.org/abs/1402.2002) concerns the self-replicating tiling of a nonunit substitution's representation space, mixing contracting archimedean coordinates and finite places. Audit this exact tiling construction against the newly available spectral theorem and its own geometry before declaring a derived theorem; pure point spectrum alone is not an everywhere bijective coding. Investigate boundary graphs, exceptional coding multiplicity, topology and dimension with explicit separation and coverage. A finite carrier that counts mismatch intervals does not automatically count all window boundaries; Hausdorff, Minkowski and pseudo-norm dimensions must remain distinct.

[Barge's beta-substitution theorem](https://arxiv.org/abs/1505.04408) already gives pure discrete beta-substitution spectra, weak finitarity of all Pisot numbers and almost-everywhere injective arithmetic coding of the associated solenoidal automorphism. These are prior results, not necessarily new consequences of irreducible PSC. The stronger finiteness property (F) does not hold for every Pisot number: for $\beta=(3+\sqrt{5})/2$, its other conjugate is $(3-\sqrt{5})/2>0$; the conjugate of the positive element $\beta-1\in\mathbb Z[\beta]$ is negative, incompatible with a finite expansion in nonnegative digits. Investigate exact finiteness witnesses/classification, rational purely periodic expansion thresholds and mixed real/finite-place windows. Reuse [the existing beta-numeration route](beta-numeration-research-route-2026-11-27.md); do not duplicate a carry kernel or claim uniqueness among all expansions from greedy admissibility.

### F. Topological rigidity and ordered algebraic invariants

Pure point measure spectrum determines a rotation model measure-theoretically; it does not prove topological conjugacy, identical Rauzy windows or identical cohomology. The [#713 native archive](../archive/2026-12-12/c4-family-nonconjugacy/README.md) proves nonconjugacy of the literal determinant-two family and its actual greedy comparator for every positive parameter. The special comparator at parameter one is part of that proof; do not replace it with the generic three-letter comparator. Canonical proof-bank registration and general H4 hull geometry remain separate.

**Next target:** compute exact cohomological, dimension-group, asymptotic/proximal-fibre and branch invariants for literal reorderings with the same arithmetic spectral data, and find hierarchical classification/certificate criteria. General minimal-substitution conjugacy decidability is not the proposed new question; efficient, explanatory, source-bound invariants and classification of concrete parameter families are. Compare [Barge–Diamond's cohomological calculation](https://arxiv.org/abs/math/0702669) and their proximality theory under its extra hypotheses. Keep nonconjugacy, nonhomeomorphism of suspensions and spectral isomorphism as separate statements.

## 3. Activation and handoff order

1. **Now, in PSC:** P0 source correspondence and P1 complete literal certificate production/Lean reflection; A rate and edit-diameter derivations at exact scope. Use `pisot-coincidence-theory` as the natural umbrella name if the strand develops an independent manuscript.
2. **Now, in existing S-adic:** B pointwise and variable-window transfer research; catalogue eligible periodic-Pisot applications of the metric theorem while preserving its other assumptions.
3. **Next, in PSC / existing tiling research:** C norm/trace extension (principal named classical successor); F literal-family invariant classification; then D spatial residual-gap hypotheses.
4. **Parallel, dependent on proved geometry:** E boundaries/nonunit representation and numeration, bounded-remainder and diffraction consequences with exact transfer. Do not fragment into all sixteen proposed repositories before distinct theorem, evidence and ownership boundaries exist.

An extraction is justified only by a genuinely independent mathematical question, explicit canonical source ownership and nonduplicated interfaces, a first precise statement, a pinned dependency/verification plan (Mojo producers, independent controls, Lean for deductive results), and a maintainable manuscript or research corpus. No external repository was created or renamed by this register. Keep the exact native P0–P2 gates, proof-bank and ledgers authoritative. Any new theorem or computation follows normal [route preflight](research-route-preflight.md), literature and evidence policies.
