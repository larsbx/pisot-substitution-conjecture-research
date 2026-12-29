# Integral lattice and exact coefficient reflection candidate

## Work shown
### Assumptions and hypotheses
Base 09f55e0b9b943e19afb06bca347f526de7676235; includes #712. Preserve the
conditional finite-support scope. Extend the reviewed #710/#712 mechanism,
using the existing class-A lattice bridge and native row counting machinery.
No new theorem route or global seed claim.

### Derivation / reduction
Use the three tile-length coefficient vectors as columns of an integral
matrix L. Solve L delta = -shift using checked Cramer's rule; reject singular,
off-lattice and overflow cases. Reconstruct shifts; repeat literal incidence
and prefix transport at every retained edge and selected diagonal exit.
The rank binding proves native reachability by descending literal ranks.
The field binding reflects beta multiplication by the monic cubic relation,
integer addition/scaling, coefficient sums, and repeated row action.
The row-count theorem identifies a complete position set with canonical
forwardCounts. Integer coefficient differences, if nonnegative at the actual
Perron root, yield the real block inequality by the normalization and
cross-product theorems. Rational interval bounds suffice to certify signs
when the interval contains that root. The native root identification,
row membership and initial mass evaluation still need concrete reflection
from a serialized certificate in Lean.

### Evidence and replay
Ten local independent Python tests passed:
python -m pytest tests/test_best_peres_contraction_oracle.py tests/test_best_peres_field_binding.py -q
The actual Tribonacci substitution 0→01, 1→02, 2→0 has cubic
beta^3-beta^2-beta-1=0 and lengths (beta,beta²-beta,1). For supplied strict
carrier [(0,1,0),(1,2,0)], positive retained rows are [one occurrence
at (1,1) targeting state 1, empty], diagonal loss (0,0) at both.
D=1 and q=3/4 give coefficient differences (-1,3,0) and (0,3,0).
The independent JSON replay rebuilds rows, integral lifts, ranks,
coefficient differences and exact rational root interval comparisons.
Mojo Cramer lift integrated into the existing native test source.
Hosted Lean workflow candidate checks all 6 rank and 11 field endpoints.
Local Lean and Mojo tools unavailable; no fresh native or axiom receipts.

### Negative controls
Off-lattice and singular length matrices; reducible cubic; malformed interval;
forged serialized multiplicity, residual, q, missing support; earlier rank,
boundary, closed-cycle and empty-carrier cases. No floating approximation.

### Non-claims / remaining gaps
A JSON checker in Python is not a Lean reflection proof. The Lean field
theorems still require root membership and exact initial row/mass evaluation
premises. Need source-bound exporter/decoder and verified reflection of
these premises, then exact-head hosted replay and mutation checks.
No global seed completeness, realizability, C4, S-adic or universal PSC claim.

## December 12 post-merge replay repair candidate

The [exact #714 hosted replay](https://github.com/larsbx/pisot-substitution-conjecture-research/actions/runs/49007721947/job/150771447252) failed at `BestPeresFieldBinding.lean:112`: `mul_le_mul_right hpow` is not the equivalence expected by `.mp` in the pinned API. Its elaborated `block_of_cross_product` and `coefficient_block` receipts included `sorryAx` after the error; retain that historical failure. The repair changes only the proof of the normalized block inequality: explicitly rearrange the cross-multiplied inequality by ring identities, then cancel the strictly positive factor with `le_of_mul_le_mul_right hcross hpow`. The exact arithmetic subproof was compiled in isolation at Lean 4.34.0-rc2 and emitted only `propext`, `Classical.choice`, `Quot.sound`. This is not yet a complete module receipt: require the existing dedicated reverse replay with every declared endpoint on the repaired source. Root/row/initial-mass reflection and actual complete support remain distinct; no mathematical premise or canonical claim changes. Historic #714 route failure was target movement, not proof acceptance.
