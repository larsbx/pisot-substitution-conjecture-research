# Nine-deficit signed chart drains: reproducible witness and high-counter reduction candidate

2026-12-02. Baseline main 9d8c2c47b98b1e9a6ed99e174733167b39e02fe3, module blob d81d925dbc89b2c291d7572b29a57cbace6e20b4. Follow-up to [#671](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/671) and its [P1 reproducibility finding](https://github.com/larsbx/pisot-substitution-conjecture-research/pull/671#discussion_r4764356617).

Status: research evidence and written proof candidates, not Lean-certified endpoints. No claim ledger promotion, no change to the active Lean module or proof bank. Lean, Lake and Mojo were unavailable in the local execution environment; the exact Python scripts are bounded calibration/regression oracles, not a canonical census or replacement for the required Mojo port and kernel replay.

## Work shown

### Assumptions and hypotheses

Use the standing rank list of [the tilted rotation note](bh-nine-deficit-uniform-selection-2026-11-30.md): L ranks, each weight w_i=b_i-1 >= -1, net 2, at most nine deficits, exactly two A marks. Let S and A be the integer prefix counts of net and A marks. The positive surplus budget is <=11. Put r=L+1. Q and T have signed original-track offsets (-2-a,-(r+1+t),2) and (2+a,r+1+t,-1), respectively, multiplied by the sign. Here a is in [0,2], t in [0,r], and rank is 10t+5f+4-a, f=1 for Q and 0 for T.

The high-counter statements assume 12<=s<=L. Use the companion length and literal overlap propagation of #671. For the literature scope, inherit the cut-to-occurrence comparison and limitations of [the net-three note](bh-permanent-two-net-three-2026-11-29.md) (Minervino–Thuswaldner, Akiyama–Lee, Barge–Stimac–Williams). The new step is a combinatorial specialization of the existing rotation lemma, not a new spectral theorem or an asserted novelty result.

### Derivation / reduction

Let j=s-1, K=L-j and let e be the minimum omitted net S(p)+2-S(K+p) over 0<=p<=j. If e>=3, then S(j)>=e, S(K)<=2-e<=-1, and S(K+p)<=S(p)-(e-2). For any integer 2<=g<=s+e-1, suppose all length-g windows have nonnegative net. Apply the existing theorem no_two_window_walk to the original walk S with M=j, G=g, c=-1, d=0. S(0)=0>-1, S(K)<=-1, and for j<z<g, the step bound gives S(z)>=S(j)-(z-j)>=1. All hypotheses hold, a contradiction. Thus a negative length-g window exists, with no tilted size restriction.

The Q(2+a,s) omission entry gives T(2+b,t) with t=s-1-a+e and b the omitted mark count. Since e>=-9 and a<=2, t>=0. If t<=s, its rank is lower even at equality. Otherwise e>=a+2. For e=2 this forces a=0, and the existing tilted rotation gives a length-s return gap of net <=0, sending the entry to Q with counter s-1-b+w in [0,s-1]. For e>=3, every current high T counter t<=s+e-1 has a negative gap of length t by the preceding rotation. This also implies t<=L. A T-to-T literal cut reverses the orientation sign and sends t to t'=t-1-a+w, where w is that gap's net and the new mark excess is its mark count. With t>=12, -9<=w<=-1 and 0<=a<=2, we have 0<=t-12<=t'<=t-2. Iterate to t<=11, or stop as soon as the root rank is lower. For an initial Q(2,s) and e>=3 the latter uses at most 1+floor(e/2) cuts. Literal offsets follow by M(x,y,z)=(2z,x+(r+2)z,y+rz) and subtracting the actual gap prefix vector on the positive orientation; reverse the physical cut indices for the negative orientation. No free track-swap edge is assumed.

For e=6 and failed tilted size condition, 3K>=4(s+4) implies K>=j. The end omissions are disjoint and the middle net S(K)-S(j)<=2-2e=-10, impossible with nine deficits. More generally K>=j implies e<=5.

T-return selection: suppose q(t-1)<=L and q(a+2)>11. If every length-(t-1) gap has net >=a+2, partition the prefix of length q(t-1) into q disjoint windows: its net would exceed 11, impossible. Thus a gap with w<=a+1 exists. The literal T-to-Q return has counter u=t-2-a+w.

**Boundary correction to the preliminary Lean candidate.** The lower bound u>=0 does not follow from w>=-9 at t=12,a=2. One must choose a gap with w>=-(t-2-a) as well. Outside that exceptional case the lower bound follows directly. In the exceptional case the only bad low window has w=-9. If such a window is selected, every deficit lies inside it, and the q>=3 disjoint blocks guarantee a length-11 window with nonnegative net (at most one of the disjoint blocks can have net -9). Move the window one position at a time from the bad window toward a nonnegative window. Adjacent window nets differ in absolute value by at most 12 because every individual weight lies in [-1,11]. The first window whose net exceeds -9 therefore has net in [-8,3], exactly the safe range. This proves the corrected selection statement. In every case 0<=u<=t-1 and the Q return lowers rank. The preliminary uncompiled Lean proof used an unjustified omega lower bound and is not integrated.

If L>=6(s-1), the T-return criterion holds for every high counter t<=s and every a. Q macro boundaries do not increase counter and strictly lower rank; an equal-counter Q-to-T macro is followed by a T-to-Q return with smaller counter. Strong induction (T first at each s) reaches a signed Q/T chart of counter <=11. Existing strictness bounds for 0<=t<=r and 0<=a<=2 apply to the endpoints, and the literal-path theorem propagates strictness to the original ordered tracks. This is a written reduction candidate; it does not prove the low-counter or boundary terminal obligation.

### Evidence and replay

Run from repository root using Python 3 without -O:

    python3 oracles/python/psc671_replay.py
    python3 oracles/python/psc671_stress.py
    python3 oracles/python/psc671_high_charts.py

The first script independently reconstructs L=202, s=12. The one-based +1 ranks are 8,9,10,11,57,117,177,199,200,201,202; the -1 ranks are 12,27,42,72,87,102,132,147,162; A marks at 57,117; other weights zero. All twelve width-11 omissions have net 4, every length-14 gap has net >=-1, and K=191 fails the tilted bound. Exhaustively enumerate all 203 squared ordered C-mark pairs per expanded signed state, retain exactly valid Q/T chart targets, compare with the independent gap formulas, and use rank strictly less than the root as the exit predicate. Depth caps 1,2,3; the counts (literal chart edges, new signed states, exit states) are (23,3,0), (429,14,0), (3174,39,5). The path (191,0),(25,10),(11,24) uses zero-based top/bottom C-mark indices and yields signed offsets (2,219,-1),(-2,-218,1),(2,215,-2), with ranks 154,144,119 below root 129 at the endpoint. The first two levels are exhausted in this chart move set, not in the full overlap graph.

The second script uses seed 671, 600 constructed beyond-bound lists, s in {12,13,17,24,40}, e=4,5, and 3 centre sizes per s, 20 repetitions. Observed one/two drains for e=4:77/223; e=5:12/288. The third uses seed 672, 630 constructed lists, 7,560 signed high roots and 34,830 original C-mark edges, maximum path 30. It checks independent expanded word prefixes, exact integer incidence updates and macro rank descent; it also forces the T-return branch with marked excess. These are bounded seeded calibrations, not universal certificates. The scripts abort on invariant/receipt mismatch.

### Negative controls

Moving the A at rank 57 to rank 11 restores three depth-two exit states. The L=25,t=20,a=0 T chart with +2 at rank 13 and both A marks at rank 25 has 13 one-edge chart targets, minimum rank 207 > root 204; the two-edge path through Q(2,20) reaches T(4,19) at rank 192. This refutes unconditional one-edge descent, not multi-edge descent.

The t=12,a=2 boundary calibration has nine -1 weights followed by two zero weights, a +11 weight, then 21 zeros; both A marks at rank 1. The first length-11 window has net -9, invalid return counter -1. A safe gap exists and the exact signed return is checked in both orientations.

### Non-claims / remaining gaps

No universal BH closure, no end-to-end permanent-two BH, no PSC closure. General short-centre T macro descent, counters 0..11, r=L+1 boundary, and anchor coverage remain open. The current change preserves the P1 witness and conditional written proof; Lean implementation, fresh kernel replay, axiom audit, proof-bank regeneration, and canonical Mojo verification remain pending. No existing formal declaration is changed or promoted.

**Dated continuation (2026-12-02).** The long-centre condition is removed at the written-proof level by the [positive complementary-gap chain](bh-nine-deficit-positive-chain-2026-12-02.md). The archived Lean extension remains uncompiled; low-counter and terminal coverage remain open.
