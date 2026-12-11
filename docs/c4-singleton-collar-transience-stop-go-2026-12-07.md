# C4 — remove the minimum image length premise without changing inflation

**Decision:** proceed at the original positive expanding length
substitution. This is an exact extension of the previously reviewed
whole-tile collar spectral argument, not a new recognizability theorem.

The preceding
[actual graph review](c4-actual-stack-spectrum-stop-go-2026-12-07.md)
and
[whole-tile collar review](c4-whole-collar-graded-paths-stop-go-2026-12-07.md)
are still applicable. Rechecked the primary sources: Anderson–Putnam (1998),
[original publisher abstract](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/abs/topological-invariants-for-substitution-tilings-and-their-associated-castalgebras/5D7DB90543165287CA5C4CBF012323F5);
Barge–Diamond (2008), [Introduction and Lemma 2](https://arxiv.org/pdf/math/0702669);
Barge (2015), [actual stack factors and Proposition 19](https://www.numdam.org/item/10.24033/bsmf.2691.pdf).
The first two concern collared/cellular presentations and limit cohomology;
the last concerns the actual equivariant stack injection with hypotheses.
None of these is used as an assertion about the full finite edge
characteristic polynomial or the injectivity of arbitrary stack factors.

The old rectangle identity fails on a one-letter image (the joint
left/right neighbor term is real). Keep that negative control.
Instead, central letters with singleton images merely transmit this
mixed term to the next central letter; each central label with two
or more children kills the mixed term on its next cochain pullback.

An infinite singleton chain is impossible in a positive expanding
length substitution: after n singleton steps its tile length would
be beta^n times the starting length, exceeding the maximum of finitely
many tile lengths. Therefore a uniform finite iterate of the full
triple cochain operator has additive left/right dependence. It factors
through the *same* central-plus-two-seam auxiliary space. Its
annihilator is now chi_M(X) X^(m+N)(X^k-1) for some N; the spectrum of
the original, not a powered, literal collar operator is bounded.

This avoids the earlier need to identify powered incidence matrices,
recognition and rank data merely to eliminate singleton images in
the finite collar-spectrum proof. It does not prove power transfer for
other dynamical hypotheses or discharge rank-two eigenphase detection.
The extra zero factor is essential for the written argument, not a
claim of exact root multiplicities. Keep a stationary singleton
negative control for failure of eventual rectangle factorization
when expansion is dropped. No executable census is added.
