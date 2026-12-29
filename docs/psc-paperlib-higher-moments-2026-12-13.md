# Laurent higher moments and strict-carrier growth

**Status:** candidate, not yet accepted Lean correspondence or claim-governance promotion.

## Repository and literature stop/go

At main `da0b8fabd0f3655d2ddf92acd2fca9fb1052ef9d`, #729 has been
externally merged but the dedicated 4.36 source replay was queued at
inspection. Keep its first-moment result and verification status separate.

- [Liu–Liu final manuscript source](https://github.com/smilexiaoyu/pisot-substitution-paper/blob/df590834239dcfa8c9e170946674a1c7f51c48e6/main.tex):
  positioned Laurent chains, closed paths, fraction-field comparison.
- [PaperLib pinned finite comparison](https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/NativeFiniteComparison.lean)
  and [fast cycle of disjoint parents](https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum/NativeFast.lean):
  actual occurrence lists and positive parent overlap, not any abstract cyclic graph.
- [Native K3](../proof/PscVerif/PscVerif/Intertwiner3.lean),
  [K4](../proof/PscVerif/PscVerif/Defect4.lean) and [K5](../proof/PscVerif/PscVerif/Defect5.lean):
  use the exact scattered-word counts, and the collision corrections in
  native infiltration identities. A commutative prefix population cannot
  encode the entire noncommuting tensor.
- [Native strict cut-pair exclusion](../proof/PscVerif/PscVerif/StrictSystemCore.lean):
  a cut pair in a complete closed strict system has no aligned literal
  equal-letter witness, even after arbitrary iterations.
- [Best–Peres separate audit](best-peres-2026-12-11-audit.md): no transfer of
  PaperLib coefficient-norm comparison into an unproved explicit exponent.

Decision: proceed with finite-degree symmetric prefix projections and a
strict-system-to-fast-cycle obstruction. The route is distinct from the
full native G1 geometry, spectrum, arbitrary recurrent carrier extraction,
and the independent Best–Peres estimate. See the
[pinned consultation](route-preflights/2026-12-13-paperlib-higher-moments.json).

## The higher-degree identity

For prefix labels $a_1,\ldots,a_r$, define the falling coordinate weight
at an integral vector $x$ by
$$
P_{a_1\ldots a_r}(x)=
\prod_{j=1}^r\left(x_{a_j}-\#\{i<j:a_i=a_j\}\right).
$$
This product counts assignments of distinct prefix occurrences to the
labelled slots. For example the repeated prefix $aa$ has weight
$x_a(x_a-1)$, not $x_a^2$ or $\binom{x_a}{2}$. Its two permutations
count the same ordered word with multiplicity two.

Let $C(w)=\mathrm{wordChain}(0,w)$ be the actual PaperLib chain of a
positive word at the common origin. Use PaperLib's actual additive
`edgeScore` on a positioned edge $(x,b)$ with weight
$\mathbf 1_{b=e}P_{a_1\ldots a_r}(x)$.
For $r=2,3,4$, the source bridge proves
$$
F_{a_1\ldots a_r,e}(C(w))=
\sum_{\pi\in S_r}N_{a_{\pi(1)}\ldots a_{\pi(r)}e}(w),
$$
where $N$ is the existing native scattered-subword counter
`n3`, `n4`, or `n5`. On the actual signed chain difference this gives the
same permutation sum of native $K_3,K_4,K_5$ coefficients. This is full
prefix symmetrization for every choice of ternary labels, with repeated
permutations retained, not just single-coordinate power moments.

The native count proof inserts the first letter: a new prefix assignment
uses that occurrence in exactly one eligible labelled slot. This is the
discrete step identity for the falling coordinate polynomial. The
positioned-edge proof appends a last letter, using `wordChain_append`,
additivity of `edgeScore`, and the native count identity at its actual
prefix vector. The pair formula follows by subtraction before norm
measurement. For a common zero origin, every substitution iterate is
bound to the original native word substitution. Under the existing
lower-degree equivalence hypotheses `Equiv2`, `Equiv3`, and `Equiv4`,
the actual native tensor push-forward identities `k3_subst`, `k4_subst`
and `k5_subst` then give the projected action. There is no new claim
of an autonomous operator on the projected space, nor a claim of full
ordered tensor recovery or arbitrary translated-origin equivalence.

### Why it is useful and what the projection forgets

A nonzero projected moment certifies a nonzero full Laurent chain even if
all degree-two moments vanish. The actual native Thue–Morse calibration
pairs of lengths 4, 8 and 16 have projected higher defects −2, 12 and −192
at the repeated prefix 0 and final label 1. They are not Pisot examples.
An arbitrary tensor antisymmetric in the first two slots can have a zero
degree-three projection while remaining nonzero. The formal control uses
an abstract alternating tensor; it is not claimed to be a realizable
leading defect. The independent computation also checks the lower-degree
agreement of the literal calibration pairs.

## Quantitative strict-system obstruction

The canonical `StrictSystem s C` is finite, nonempty, noncoincident,
irreducible and closed under **every actual ordered child**. A recurrent
subgraph with outgoing occurrences or omitted children is not such a system.

A strict system supplies an actual cut pair `(i,j)`. At each depth, a
common positioned descendant for the two parent letters at origin zero
would supply equal-label split witnesses and equal prefix populations.
By native `StrictSystem.not_witness` this is impossible. Positive
Perron lengths make their common-origin parent overlap positive. Therefore
PaperLib's actual `fast_cycle_of_disjoint_parents` produces a nonzero closed
chain $D$ and $c>0$ with
$$
c\beta^n\leq\|A^nD\|_1\quad(n\geq0).
$$

Now fix any nonzero closed chain $C_0$. At irreducible Pisot incidence and
positive Perron lengths, the actual upstream fraction-field independence
and finite-span comparison give a fixed $K>0$ satisfying
$$
\|A^nD\|_1\leq K\|A^nC_0\|_1.
$$
Combining the inequalities gives $\|A^nC_0\|_1/\beta^n\geq c/K>0$.
This is the quantitative obstruction for **every specified nonzero
closed chain**, not just a low-degree nonzero moment. The constant is
allowed to depend on the substitution, lengths and reference chain;
no algorithm for that constant or uniform cross-substitution estimate is
asserted.

With a balanced literal pair and a nonzero projected native $K_3,K_4$
or $K_5$, the moment correspondence certifies that its signed chain is
nonzero; the literal boundary theorem certifies it is closed. The
obstruction specializes directly to those pairs. Conversely, any supplied
nonzero closed chain with normalized Laurent mass tending to zero rules out
the complete strict system by the positive lower bound. A distinct
composition file consumes the exact pinned extracted positive-rank
PaperLib small-cycle theorem (the #717 parcel, required to be verified in this gate as a
separate upstream step) to discharge this hypothesis for primitive,
irreducible ternary Pisot data and a positive Perron row. This does not
invoke either stationary spectral endpoint or the G1 result, and does not
supply arbitrary failure-to-carrier extraction, least hitting times, finite
renewal enumeration, higher-degree ordered sector classification, or an
independent nonstationary theorem.

## Source and verification

The isolated archive contains:

- `HigherPrefixCounts.lean`: 28 native arithmetic/projection/control endpoints.
- `HigherMomentCorrespondence.lean`: 13 actual Laurent-chain correspondences.
- `LiteralRecurrentExclusion.lean`: eight literal cut-pair and growth endpoints.
- `MomentStrictTransfer.lean`: six nonzero-projection and strict-growth bindings.
- `StationaryStrictExclusion.lean`: one final composition, explicitly dependent
  on the five separately audited positive-rank small-cycle declarations.

The new gate expects 56 new and 11 reused declaration-keyed standard-only
recursive axiom receipts, building 20 canonical native predecessor
modules under pinned Lean 4.36.0 from actual source. The separate native
4.34 job replays the 28 native endpoints from the actual canonical closure.
Neither #729's proof declarations nor #717's native G1 final theorem is
imported. The prior word-chain subtraction expression is pinned and
used as written, without loading the pending #729 proof object.

No issue or canonical proof-bank status changes are entailed by merely
committing this source. Fresh exact-head workflows and all applicable
checks are required. Independent human validation remains pending.

### Available local evidence

- Exact-base whole-tree consultation, source pins (six PSC parcels, 21
  upstream files including toolchain and manifest), 20 transitive native
  modules, mutation controls, Python and YAML syntax passed.
- Independent integer calibration checks every word of length at most five
  over three letters: 9,828 degree-three, 29,484 degree-four, and 88,452
  degree-five projected moments. The Thue–Morse strict-system and a
  deliberately incomplete carrier provide controls outside the assumed
  Pisot/closed scope. Bounded checks are not proofs.
- A narrow independent Lean 4.34 diagnostic compiled 25 arithmetic and
  projection endpoints with standard-only recursive receipts, extracting the
  actual needed native count declarations and append lemmas from the pinned
  tree; the three full native projected substitution endpoints were
  excluded from this diagnostic, not assumed or admitted. The first
  diagnostic failed at two equality-case normalizations, the second at
  a missing isolated Fin Fintype import; their selected exact failures
  and digests and the third diagnostic log are preserved in the archive.
  The third diagnostic header had a deprecation warning; the actual
  candidate uses its existing canonical imports instead. A few style
  linters are scoped off in the repeated finite polynomial case proofs,
  not Lean kernel/axiom checks or the receipt policy.
- Complete canonical local rebuild was still in progress; no Lean 4.36.0
  installation with its fresh dependency closure was available locally.
  The dedicated hosted gate is required for actual acceptance.

### Current-base integration reconciliation

Main advanced from `da0b8fabd0f3655d2ddf92acd2fca9fb1052ef9d` to
`531c2f66e81d8fccd20367d8e99cb30d5f98ca43` after independent renewal,
roadmap and Best–Peres work. Reconstructed and matched the actual main Git
tree `3f4bbdc95b9986e933b68bf3717302957196bce7`. All 20 native
predecessors and six PSC parcel/helper pins are byte-identical to the prior
base; all 21 pinned upstream file blob identities were rechecked. The
five candidate Lean files and original diagnostic evidence are unchanged.
Refresh the route consultation and re-run both complete exact-head gates.

The adjacent #729 source replay
[49101901554](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/49101901554)
failed at `Psc.Cyclicity.wedge2_transpose_mul_mul` under 4.36 after the
PaperLib source build: the remaining closed finite-index applications were
not reduced by the prior proof. The same native source blob remains at this
base, and #730 is a separate, still-unaccepted compatibility candidate.
This is an integration risk, not a #731 Lean failure receipt. The original
#731 run 49109772137 was queued at inspection. Preserve all actual attempt
histories and require a fresh native and cross-source replay; do not
substitute a patched extraction or rely on either prior final theorem.

## Post-merge source-pin correction

After #730 was externally merged from `62f8e3bb`, exact review established
that the intermediate replay's actual blob was
`ae5e2ad8bccc744c929207d1450a58ddc76a9705`; the merged higher-moment gate
instead stored a different full digest sharing only the prefix. That gate
therefore refused source binding before Lean compilation and produced no 67
endpoint receipt set. Rebind both G1 helper layers to the new exact-current-
main verification candidate, retain the malformed digest as a refusal
control, and rerun against main
`fd23f3c080c213cc4358dc2c8ba23f2926cde177`. The five higher-moment theorem
sources, receipt inventory, and mathematical scope are unchanged.

### Goal-closing Cyclicity source refresh

Exact-head run 49294037056 correctly refused pin drift after the shared
Cyclicity source changed. The successor replay is source-bound to ancestor
`f589ff6245b115ff7ef9699fd13620b78bee8cb1`, which contains the goal-closing
Lean 4.34/4.36 dual-normal-form proof. The five higher-moment declarations,
strict-system exclusions, PaperLib source and standard-only axiom boundaries
are unchanged.

### Explicit exterior-square source refresh

The successor source closure is pinned to
`3a0a40efb656a272d0a9926236237b0a3d7dce66`. It materializes the nine
`wedge2` minors before matrix multiplication, avoiding toolchain-sensitive
lookup simplification while leaving the higher-moment and strict-exclusion
declarations unchanged.

### Exact-head helper-chain maintenance after run 49317876049

Both higher-moment jobs at exact head `3404b95b17bebd94f176767beae1b41162896839`
refused the stale `paperlib-native-g1/replay_lean.py` Git-blob pin before any
source compilation. Runs/jobs 49317876049/151752743740 and
49317876049/151752744356 remain failed maintenance receipts, not mathematical
counterevidence. The successor pins the actual G1 replay helper, the explicit
`NativeTorusLift` receiver repair, the corrected intermediate candidate and the
complete intermediate replay helper. The higher-moment statements, 52 named
receipts, native dependency base and unsuccessful historical controls are
otherwise unchanged; both fresh jobs must rerun on the same exact head.

### Cross-toolchain SignedIntertwiner repair after run 49332010597

At exact head `0d3f8416e4d5746cd196c4413a7b25017a952dfe`, the native-counts job
passed its complete fresh arithmetic build and recursive axiom audit. The
PaperLib 4.36 job rebuilt the earlier native chain and then exposed implicit-
transparency failures in the existing matrix-simplifier proofs of
`q2full_mul_ssign`, `q3_mul_ssign` and `q2_mul_ssign`. Run 49332010597, job
151803480555, artifact 16780922176 and SHA-256
`d37c278a97178127a51d9365f054b81bbe2749ad701f90f986968836c0f72d20`
remain the failed cross-source receipt. The successful native artifact is
16779453624 with SHA-256
`bba6daebded7b0cf45bcde857d41f2d2c8ac3eb87b3d088a70d6203975fc0050`.

The successor replaces only version-sensitive matrix unfolding with explicit
finite-sum goals and the same existing `k2_rep`, `k3_rep` and
`wedge2_mulVec_kw_rep` theorems. Public definitions, statements and receipt
names are unchanged. The higher-moment replay is source-bound to the exact
commit containing that repair and the final intermediate candidate; both
native 4.34 and PaperLib 4.36 jobs must rerun.

### Degree-four explicit multiplication witness after run 49377158699

Exact head `28af224492ac3fe7ae53691db0b82c79db5f27f2` completed a fresh 7,643-job
PaperLib 4.36 source build, rebuilt the repaired `SignedIntertwiner`, and passed
the independent native higher-count closure. The cross-source build then
reached the canonical `Defect4.q4_mul_ssign` proof and exposed the same
implicit-transparency failure one degree higher: rewriting the already
elaborated matrix product could not match its opaque `Q4` presentation. Run
49377158699, job 151965580279 and artifact 16805355010 (SHA-256
`74fd7d89833b945abc426d25349471d0f8ee52614c1bf724a13dfb7d52860087`)
preserve the exact failure.

Source commit `6d939f09f2d7daf194f4820c8fdad1d0558a3ecf` replaces only that
version-sensitive proof with fully typed `Matrix.mul_apply` witnesses and the
existing `k4_rep` theorem. The public definition, theorem statement,
hypotheses, negative controls and permitted-axiom contract are unchanged.
The generated proof-bank inventories were regenerated from the same source.
The higher replay is pinned to this source commit; native Lean 4.34 and
PaperLib 4.36 exact-head jobs must both rerun before acceptance.

### Current-main reconciliation after #734

Main advanced by eight commits to
`67d876192215b49a679d779de7902b9d5331c497` through the independently scoped
generic exact-arithmetic and coincidence-certificate work in #734. Its changed
paths do not include any of the 20 native higher-moment predecessors, the six
local theorem parcels, or the 21 pinned PaperLib source files. Merge commit
`1dded8e1048c2907b2220db262fff64170a93707` preserved both append-only ledger
entries; successor `556433bd8c5dde7065602306ce1f5c953e22249a` restores the complete ledger
bytes after detecting a truncated connector upload. The replay is bound to
that corrected merged tree. Refresh the route consultation and rerun all
exact-head and prospective-merge gates; no #734 result is imported into the
Laurent proof or used to widen its scope.
