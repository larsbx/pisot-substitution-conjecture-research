# Unconditional high-chart descent by positive complementary gaps

2026-12-02. Follow-up to [#674](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/674), merged at fb3294602a89b6450369cd67f648b6cb58a41d63. Integration base d8caab47856dce6717fbfe1f89801de90345d737; BHNineDeficitSelection.lean still has blob d81d925dbc89b2c291d7572b29a57cbace6e20b4. All fifteen workflows for #674 reported success, not evidence of verification of the present extension.

Status: written mathematical argument, exact bounded calibration and archived **uncompiled** Lean candidate, not kernel-certified endpoints. No changes to the active Lean module, proof bank, or claim statuses. The local environment lacks Lean, Lake and Mojo; Python is a bounded regression/prototyping oracle rather than a canonical census or substitute for the Mojo port. The targeted literature decision is inherited from [the cut-to-occurrence route](bh-permanent-two-net-three-2026-11-29.md) and [#674's signed drain note](bh-nine-deficit-signed-drain-2026-12-02.md); the new step specializes #671's bounded-walk rotation, not an asserted novel spectral theorem.

## Work shown

### Assumptions and hypotheses

Rank list length L>=12, weights w_i=b_i-1>=-1, total net 2, at most nine deficits, exactly two A marks. Positive surplus <=11, hence any contiguous gap or disjoint union has net in [-9,11]. S and A denote the two prefix counts; r=L+1. For excess a in [0,2] and counter t in [0,r], signed T(a,t) and Q(a,t) have positive offsets (2+a,r+1+t,-1) and (-2-a,-r-1-t,2), respectively, multiplied by their sign. Rank is 10t+5f+4-a with f=1 for Q. These packets are strict by the companion-length bounds in #671; negation exchanges the inequalities. Sign changes do not change original track order and are not free moves. Every step selects actual ordered C occurrences. The high-counter region starts at 12. The previous all-high-Q and boundary arguments are written dependencies, not new formal certificates.

### Derivation / reduction

**Positive complementary-window lemma.** If every length-j window has positive integer net, 1<=j<=L, every g with 1<=g<=L-j+1 admits a positive window. For g=1, total net 2 supplies a positive rank. Otherwise suppose every g-window is nonpositive. Apply the merged no_two_window_walk to F=-S with K=j, G=g, M=L-j, c=-1, d=0. F(0)=0>-1, F(j)<=-1, F(x+j)<=F(x)-1 for x<=M, and F(x+g)>=F(x) when the window fits. There are no excluded residues M<z<g because g<=M+1. Contradiction. This is untilted rotation on the negative walk, not a size-dependent reverse tilt.

**Uniform high T selector.** Fix 12<=t<=L. If a t-window has w<=a, its signed T-to-T drain sends the counter to t-1-a+w in [0,t-1]. Otherwise every t-window has net >=a+1. Set j=t-1. Choose a j-window of minimum net m, with b A marks. Extending any j-window by one rank of weight <=11 yields m>=a-10. The T-to-Q entry Q(b,q) of the same sign has q=t-2-a+m>=t-12>=0. Complementing the first j-window gives m<=2+L-j and hence q<=r-a<=r. If m<=a+1, q<t and this is a lower-rank endpoint.

Otherwise m>=a+2>=2, d=m-a-2>=0 and q=t+d. All j-windows are positive. At any intermediate Q(b,q) with t<=q<=r, choose the following actual cut.

- If q>t, or q=t and b<=1: use a positive gap of length g=r+1-q in [1,L-j+1]. With net w in [1,11] and marks p in [0,2], the Q-to-Q cut gives Q(2-p,q-b-w) of opposite sign. Its counter is <q and >=0: when q>t, q>=13>=b+w; when q=t and b<=1, q>=12>=b+w.
- If q=t and b=2: use a positive gap of length g=r-q, which is >=1 since t<=L and <=L-j+1. The Q-to-T cut gives T(2-p,q+1-b-w) of the same sign. Its counter is in [0,t-2]. This safeguard avoids the possible -1 counter at t=12, b=2, w=11.

Iterate the Q-to-Q step until the counter falls below t or use the safeguarded Q-to-T step. There are at most d+1 chain cuts, plus one entry. The endpoint rank is smaller since 10(t-1)+9 < 10t+4-a for a<=2. The exact integer incidence acts as M(x,y,z)=(2z,x+(r+2)z,y+rz). On the positive orientation the cut subtracts the gap vector (p,g+w,g); on the negative orientation reverse the ordered cut indices and negate the displacement. All intermediate counters are in [0,r]. Apply overlap_reach_of_literal_path using the same companion lengths from the strict endpoint to recover strictness along the original ordered occurrence path.

**Six-cut bound.** If 2j<=L, the end j-windows are disjoint and their complementary middle has net <=2-2m and >=-9, giving m<=5. If 2j>L, the end complementary segments of length h=L-j are disjoint, each with net <=2-m. Their combined net is >=-9, so 4-2m>=-9, giving m<=6. Thus d<=4 and the construction uses at most six cuts, a sufficient bound not asserted sharp. There is no centre-length restriction. The depth-three negative control rules out a uniform two-cut bound.

**Complete high region.** #674's all-high-Q argument uses a least width-(t-1) omission e. Entry yields T at t-1-a+e. If this is <=t it lowers rank even at equality; otherwise e>=a+2. At e=2, a=0, the existing tilted rotation gives a safe net<=0 return to smaller Q. At e>=3, the previous negative-window lemma yields drains at all high T counters until counter <=11. At t=r, T(a,r) enters Q(2,r-a) using the full gap; if a=0, the next zero-length gap gives T(2,L). At Q(a,r), any positive one-rank gap gives Q(2-p,r-a-w) of opposite sign. All upper-boundary endpoints have lower rank and counter nonincrease. Strong induction on rank 10t+5f+4-a, permitting temporary increases only inside the finite macros, gives a written reduction of every signed high Q/T chart to some signed chart with counter <=11. There is no remaining centre-size premise. The formal six-edge length bound and the full high-to-low induction still need assembly in Lean.

**Low-counter interface.** No signed Q/T chart has a one-edge common-start (zero-offset) child even allowing arbitrary child letters. For positive Q, inflation produces A-coordinate 4, and any difference of prefixes has A-coordinate between -2 and 2. For positive T, inflation has A-coordinate -2 and C-coordinate t+1>0; the cancelling prefix difference would need A-coordinate +2 and C-coordinate -(t+1), impossible since prefixes of the same word are coordinatewise nondecreasing. Negative signs reverse the argument. Counter-zero charts have no child within the signed Q/T family: positive Q0 needs a C gap of r or r+1, which exceeds L; positive T0 can only give negative T with identical C marks and counter -1-a, or positive Q with bottom mark one later and counter -2-a-w<=-1 (w>=-1). This is a restriction of the chart family, not a counterexample to BH. A terminal proof must use other overlap families or mixed child labels.

### Evidence and replay

Run Python 3 without -O from the root:

    python3 oracles/python/psc674_positive_chain/check.py > /tmp/psc674-positive.json
    diff -u oracles/python/psc674_positive_chain/output.json /tmp/psc674-positive.json
    python3 oracles/python/psc674_positive_chain/chart_reference.py

The first two commands reproduced the saved output byte-for-byte using Python 3.13.5. The checked-in replay and reference have Git blobs 031c6dd724109c0ceccc5aaf8daec0f9ac9a6ede and 7ae2714906c31342524b81530512e0b2459c9620, respectively. The last command independently enumerates all ordered C-mark pairs in the depth-three witness and compares them against gap formulas; its exploratory older selector is not used in check.py. The scripts preserve exact integer offsets, expanded-word prefix counts, original track ordering, valid endpoint counters and rank decrease. No float root approximation is used; strictness follows from the source companion-length theorem.

Seed 674 attempts 9,000 lists, accepts 8,500 after explicit construction restrictions, and exercises 51,000 signed T roots and 81,532 complementary widths, checking 69,614 macro edges. Counts: 25,392 direct drains, 7,172 returns, 18,436 positive chains (18,258 two-cut, 178 three-cut); 3,824 of those chains use the Q-to-T safeguard. Seed 675 attempts 300 lists, accepts 287, and exhausts all high signed Q/T states for those lists: 91,272 roots, 647,520 physical edges, max path 38, every endpoint counter <=11. The new constructive selector never uses BFS fallback. Assertions abort on an invalid cut, counter, rank, or receipt mismatch. These finite seeded controls calibrate the mathematical proof, not all possible lists.

### Negative controls

The L=32,t=29 witness has weights [-1,-1,-1,-1,0,1,1,1,0,0,1,0,1,0,0,0,0,1,1,1,0,0,0,0,0,1,1,0,-1,-1,-1,-1], A marks at one-based ranks 16 and 23. The independent exhaustive ordered-pair enumeration for depths 1,2,3 checks 9,66,247 chart edges, with 0,0,13 distinct lower-rank targets. The new constructive positive path from T(0,29)+ uses zero-based ordered C marks (28,0),(27,26),(17,21), yielding Q(2,33)+, Q(2,30)-, Q(2,25)+. Endpoint rank 257 <294; both orientations are replayed. The depth bound is scoped to the signed Q/T move set.

Underflow fixture: L=t=12, weights [-1]*4+[0,11,0]+[-1]*5, both A marks on the +11 rank. T(1,12) enters Q(2,12); the Q-to-Q gap of net 11 would yield -1. The selected Q-to-T route reaches T(0,0) in two actual cuts in both orientations. This guards against silent truncation of counters and is not a terminal BH path.

### Lean candidate and non-claims / remaining gaps

[Archived candidate](../archive/psc-positive-chain-2026-12-02/BHPositiveChainAppend.lean) is the exact uncompiled append from the continuation bundle (blob ab293b9aeeebb6231555ecebe68d2e25cec56ff6). It contains positive_complementary_gap, positive_return_net_le_six, positive_return_entry_upper, safe return bound, four signed literal cut identities, positive_q_chain, exists_high_t_literal_descent and exists_high_t_strict_descent. It is not imported by any active module. The opt-in apply_candidate.py checks the exact source blob before insertion in a local checkout. Run lake build PscVerif.BHNineDeficitSelection, full library build, kernel/axiom audit and regenerate the proof bank only after successful verification. The script is not run as part of this evidence-only change. No proof placeholders or additional axioms introduced in the candidate; elaboration/tactic failures remain possible.

The prior high-Q Lean candidates, formal whole-chamber induction, six-cut length bound, Mojo implementation, low counters 0..11, other overlap families, all anchors and complete terminal BH remain open obligations. No universal ternary BH, end-to-end permanent-two BH, or PSC claim is advanced. A green existing CI suite on this documentation/oracle change cannot certify the archived Lean candidate.
