# Even-incidence rectangle: research candidate and replay

Baseline: main 44e87fd7594c26fc2f5c226ba2354b95b97aeafa, following PR #673 (relative H3 and Fibonacci endpoint). This archived candidate is separate from the governed Lean proof bank. CI compiles its nine named endpoints and checks their axiom receipts. Passing those endpoints does not discharge the explicitly named separation, eventual killing, or rectangle-origin premises.

## Mathematical reduction

Take four positive words u_ij satisfying s(u_ij)=L_i u_ij R_j. If every s(a) has even letter counts, put W=u00 u10^-1 u11 u01^-1 in the free group. Cancellation gives s(W)=L0 W L0^-1 and all iterates are conjugate to W.

For a nontrivial reduced signed word write its maximal runs a_i^e_i, i=1,...,k, with successive labels different and nonzero exponents. Set N_a=sum of E_(i-1,i) at positions whose run label is a. N_a^2=0; G_a=I+2N_a has inverse I-2N_a. The upper-right entry of the product for W is 2^k product(e_i), nonzero. Choose 2^m greater than its absolute value; reduction modulo that modulus still separates W.

If all generator matrices are I+2^d B_a, d>=1, product expansion modulo 2^(d+1) gives I+2^d sum B_a counted with multiplicity. Even counts annihilate that sum modulo 2. Thus each substitution refresh increases congruence depth by one, including inverse generators since these are units. All iterates eventually evaluate to identity modulo 2^m. Conjugacy then contradicts the separating matrix. Hence W=1. This is the usual residual finite-2-group argument specialized by an explicit matrix detector; no general novelty claim (see Cohn, group-theory chapter Theorem 6.6, https://webhomes.maths.ed.ac.uk/~v1ranick/papers/cohnalg3.pdf).

The equality u00^-1 u01=u10^-1 u11 implies literal u_ij=p_i q_j: strip each row's maximal common prefix, and use uniqueness of reduced negative-positive words in the free group.

For a periodic tiling rectangle, pass to a common inflation period divisible by the nilpotence exponent (even_of_nilpotent). Choose negative common vertices on each row's shared left ray and positive common vertices on each column's shared right ray. exists_word and inflate_word give the padded words; left_pads and right_pads ensure common pads. Literal factorization and positive tile lengths give a common cut z=l_i+len(p_i)=r_j-len(q_j). Row prefixes and column suffixes extend the exterior agreement to that cut. If z>0, iterated inflation of left agreement forces equality of the distinct row pair; if z<0 right agreement similarly forces equality of the distinct column pair. Thus z=0, a common vertex. Apply to four seam twins of a complete eventual-range square using seam_tiling, twin asymptotic preservation, injectivity and commuting inflation. Vertex-disjointness then contradicts the shared origin vertex.

## Evidence

Local exact integer matrix and Magnus exploratory replays on Dec 2: 4686 nontrivial reduced words of length <=5 on three generators; 5200 nonempty reduced binary signed words of length <=3 across 100 even binary morphisms with images of length 2 or 4; 13200 intermediate congruence checks; 50625 binary word rectangles of words of length <=3 (831 identity loops); 16502 actual padding rectangles in that finite domain. Negative controls: odd-count period doubling, insufficient separating modulus, integral-zero commutator and cut signs. These are finite calibration results, not a canonical kernel or proof of a universal theorem. The archived CI candidate is only Lean; no Python-only theorem-support implementation is promoted under the Mojo-first policy.

## Open boundaries

The candidate checks first-order expansion, even-sum contraction, conjugacy iteration, the abstract separation endpoint, common cut arithmetic, positive/negative ray expansion, separator-zero, and conditional composition with the concrete Twin fields. The explicit detector and contraction instantiation, literal free-word normal form and actual geometry-to-RectangleOrigin bridge remain to be formalized. The existing Theorem R permits X^3 or X(X+1)^2 modulo two; only the nilpotent case is covered by the written rectangle argument. Theorem R(4), H3 ER comparison, H4 and C4 remain distinct outstanding obligations. No governed PSC claim promotion or independent review is asserted.
