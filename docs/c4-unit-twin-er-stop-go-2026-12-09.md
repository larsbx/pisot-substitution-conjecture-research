# C4 unit Twin/ER route — stop/go, 2026-12-09

**Proposed experiment.** Decide whether #702's actual `Twin`/`EventualRange` construction, which
#701's `no_rank_two_residue` turns into a rank-two exclusion for *any* irreducible incidence, can be
reused at unit determinant, by locating its nonunit premise.

**Prior art.** Unit resonance is classical: there is no nontrivial multiplicative relation among
the conjugates of a Pisot number (Mignotte, C. R. Acad. Sci. Paris Sér. I 298 (1984) 21, as cited
in Dubickas–Hare–Jankauskas, arXiv:1410.1600, Lemma 1.1); relations among conjugates in general:
Smyth, J. Number Theory 23 (1986) 243–254. The eigenvalues of a Kronecker power are the products of
eigenvalues (standard; Horn–Johnson, *Topics in Matrix Analysis*, Thm 4.2.12). Repository: Lemma U
([rank-two wall](c4-rank-two-wall-2026-11-16.md), §3) and the unit weight classification of open #705.

**Hypotheses.** For a unit, the conjugate product is `det = ±1`, so the monomial `β³α²γ²` equals `β`.
Nothing in #702's coprimality argument survives this; nothing about rank, geometry or carriers is used.

**Decision.** Redirect. Archive the refusal (`χ_M` and `χ_{M^{⊗7}}` are never coprime for a unit) as
a Lean counter-calibration, map every nonunit premise of the Twin/ER chain, and record the missing
resonance-aware interval lemma. Do not formalize Lemma U (#705 does).
