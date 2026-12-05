# Even-incidence rectangle: research candidate and replay

Baseline: main 44e87fd7594c26fc2f5c226ba2354b95b97aeafa, following PR #673 (relative H3 and Fibonacci endpoint). This archived candidate is separate from the governed Lean proof bank. CI compiles its nine named endpoints and checks their axiom receipts. Passing those endpoints does not discharge the explicitly named separation, eventual killing, or rectangle-origin premises.

## Mathematical reduction

Take four positive words u_ij satisfying s(u_ij)=L_i u_ij R_j. If every s(a) has even letter counts, put W=u00 u10^-1 u11 u01^-1 in the free group. Cancellation gives s(W)=L0 W L0^-1 and all iterates are conjugate to W.

For a nontrivial reduced signed word write its maximal runs a_i^e_i, i=1,...,k, with successive labels different and nonzero exponents. Set N_a=sum of E_(i-1,i) at positions whose run label is a. N_a^2=0; G_a=I+2N_a has inverse I-2N_a. The upper-right entry of the product for W is 2^k product(e_i), nonzero. Choose 2^m greater than its absolute value; reduction modulo that modulus still separates W.

If all generator matrices are I+2^d B_a, d>=1, product expansion modulo 2^(d+1) gives I+2^d sum B_a counted with multiplicity. Even counts annihilate that sum modulo 2. Thus each substitution refresh increases congruence depth by one, including inverse generators since these are units. All iterates eventually evaluate to identity modulo 2^m. Conjugacy then contradicts the separating matrix. Hence W=1. This is the usual residual finite-2-group argument specialized by an explicit matrix detector; no general novelty claim (see Cohn, group-theory chapter Theorem 6.6, https://webhomes.maths.ed.ac.uk/~v1ranick/papers/cohnalg3.pdf).

The equality u00^-1 u01=u10^-1 u11 implies literal u_ij=p_i q_j: strip each row's maximal common prefix, and use uniqueness of reduced negative-positive words in the free group.

For a periodic tiling rectangle, pass to a common inflation period divisible by the nilpotence exponent (even_of_nilpotent). Choose negative common vertices on each row's shared left ray and positive common vertices on each column's shared right ray. exists_word and inflate_word give the padded words; left_pads and right_pads ensure common pads. Literal factorization and positive tile lengths give a common cut z=l_i+len(p_i)=r_j-len(q_j). Row prefixes and column suffixes extend the exterior agreement to that cut. If z>0, iterated inflation of left agreement forces equality of the distinct row pair; if z<0 right agreement similarly forces equality of the distinct column pair. Thus z=0, a common vertex. Apply to four seam twins of a complete eventual-range square using seam_tiling, twin asymptotic preservation, injectivity and commuting inflation. Vertex-disjointness then contradicts the shared origin vertex.

## Evidence

The original December 2 exploratory report is superseded by this deterministic reconstruction (PR #675 review findings 4773608227 and 4773608235). It reproduces 4686 detector/Magnus cases, 5200 word/morphism cases, 13200 congruence refreshes, 50625 rectangles and 831 identity loops. The original 16502 padding figure is withdrawn as evidence: its input domain and counting convention were not retained. The replacement counts **assignments**, not distinct padded rectangles: 67311 identity-padding assignments and 49794 nonidentity-padding controls. No claim that these recover the original padding search.

### Assumptions and hypotheses

Letters are numbered 1..r (equivalent to 0..r-1); negatives denote inverse letters. Enumerate every nonempty freely reduced ternary signed word of length <=5 (4686), every nonempty freely reduced binary signed word of length <=3 (52), and each ordered pair of positive binary images of length 2 or 4 in which both letter counts are even (10 images, 100 morphisms). Rectangles are ordered row-major tuples of positive binary words of length 0..3, including the empty word (15^4). For each identity loop use every ordered tuple of four pads from {empty,1,2}; for each nonidentity loop use the fixed pads (1,empty,2,1). Padding may extend the words beyond length three.

### Derivation / reduction

For each reduced word the detector uses one elementary superdiagonal entry per maximal run. Check the exact upper-right entry against 2^k times the product of signed run exponents, and check the corresponding Magnus coefficient (product of exponents) by the truncated noncommutative expansion of each signed letter. Choose the least power 2^m strictly larger than the absolute detector entry. In the binary domain m=2,3,4 occurs for 4,16,32 words respectively. Refresh generator and inverse matrices by the ordered image words, checking depth d=2..m and the signed word's evaluation at every refresh; thus 100*(4+2*16+3*32)=13200 refreshes, each checking all entries, not a count of individual matrix entries. The independent oracle instead expands the signed substitution words and evaluates by column recurrence. The finite dimensions are <=6 and the binary modulus is <=16; no unbounded machine-integer arithmetic is claimed. Integral detector products have at most five factors with entries of magnitude <=2 off the diagonal (row-sum norm <=3^5); modular refresh products use at most four summands of magnitude <=15^2 per entry. All bounds are fixed, not a capped universal search.

For row-major (a,b,c,d), reduce a c^-1 d b^-1 and compare identity with literal row/column factorization. The native test strips maximal row prefixes; the oracle tries every first-row cut. Padding by (L0,L1,R0,R1) conjugates the loop by L0; check that exact reduced equality and the factorization equivalence. The identity domain has 831*3^4 assignments. The nonidentity domain has 50625-831 cases. The oracle additionally checks transport of an explicit factor witness. These are finite positive-word controls, not geometric padding existence.

### Evidence and replay

Canonical implementation proposed in `kernel/psc/even_incidence_rectangle.mojo`, driver `kernel/even_incidence_rectangle.mojo`, and auto-discovered regression `kernel/tests/test_even_incidence_rectangle.mojo` (contract receipt only after all checks pass). Independent reference: `oracles/python/even_incidence_rectangle.py`. From the repository root, with the repository's provisioned Mojo environment:

```bash
set -euo pipefail
expected=archive/2026-12-02/even-incidence-rectangle/replay.expected.txt
mojo run -I kernel kernel/even_incidence_rectangle.mojo | diff -u "$expected" -
python3 oracles/python/even_incidence_rectangle.py | diff -u "$expected" -
mojo run -I kernel kernel/tests/test_even_incidence_rectangle.mojo
```

The expected output is the independently executed Python oracle receipt; native execution is **pending** because Mojo and Lean were unavailable in the repair environment. The existing candidate Lean workflow is unchanged; the Mojo test belongs to the existing kernel test runner. Count drift or a failed predicate raises; an unavailable compiler does not produce a native receipt. Do not promote Python-only results to canonical evidence; the documented environment blocker must be cleared before integration acceptance.

### Negative controls

Period doubling 1->12, 2->11 fails the first depth refresh (mod 4); the nonidentity word 1 collides modulo 2; the commutator 12(-1)(-2) has zero abelianization but Magnus coefficient 1 at target 12 and integral detector entry 16. Signed-cut checks use z=-3,0,3, positive row/column lengths (4,5)/(6,7), and expansion factor 2 through four steps: the negative/positive cuts pass -32/+32 respectively; zero stays zero. This is arithmetic calibration only, not a test of tiling equality or an actual seam realization.

### Non-claims / remaining gaps

The replay calibrates the existing written reduction only. It does not instantiate the Lean separation or eventual-killing hypotheses, establish the universal literal normal form, prove the geometry-to-RectangleOrigin bridge, or establish Theorem R(4), H3 ER comparison, H4, C4 or PSC. The nilpotent mod-two incidence hypothesis and all other original proof boundaries remain unchanged.

## Open boundaries

The candidate checks first-order expansion, even-sum contraction, conjugacy iteration, the abstract separation endpoint, common cut arithmetic, positive/negative ray expansion, separator-zero, and conditional composition with the concrete Twin fields. The explicit detector and contraction instantiation, literal free-word normal form and actual geometry-to-RectangleOrigin bridge remain to be formalized. The existing Theorem R permits X^3 or X(X+1)^2 modulo two; only the nilpotent case is covered by the written rectangle argument. Theorem R(4), H3 ER comparison, H4 and C4 remain distinct outstanding obligations. No governed PSC claim promotion or independent review is asserted.

**December 5 continuation (proposed).** The archived [geometry bridge](../padded-obstruction/rectangle-origin.md) derives the original `RectangleOrigin` contract from the literal factorization supplied conditionally by #689. It uses the same common-cut and separator lemmas. The geometry and specialized spectral replay scopes are stated separately there; the present note is the historical #675 candidate.
