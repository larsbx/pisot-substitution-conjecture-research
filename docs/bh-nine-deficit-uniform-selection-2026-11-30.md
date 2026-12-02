# Uniform interval selection at Q₁(2,s): tilted rotation for the nine-deficit cells

November 30, 2026. Repository baseline `95d99e24` (main after #664 and #665), merged
forward to `efb2419e`.

## Result

Lean module: [`BHNineDeficitSelection.lean`](../proof/PscVerif/PscVerif/BHNineDeficitSelection.lean).

Write \(\mathrm{om}(p)\) for the net of the width-\(j\) omission with prefix \(p\),
where \(j=s-1\). Let \(e\) be the least such net, attained at \(p\). Put
\(K=L-j\) and \(G=s+e-2\).

**Tilted rotation** (`exists_return_of_least`). If \(e\ge2\) and
\[K(e-3)<(e-2)\,G,\]
then a return gap of \(G\) ranks with net at most \(2-e\) exists. The net-\(e\)
entry at \(p\) followed by that gap lowers the rank.

| Least net \(e\) | Size condition |
| --- | --- |
| \(\le 1\) | not needed: the exit is direct |
| \(2, 3\) | always holds |
| \(4\) | \(L<3s+3\) |
| \(5\) | \(2(L-s+1)<3(s+3)\) |
| \(6\) | \(3(L-s+1)<4(s+4)\) |

The budget of eleven surplus units excludes \(e\ge7\).

**Interval selection** (`exists_admissible_exit`). If some width-\(j\) omission,
at an end or in the interior, has net at most three, an admissible exit exists. This
strictly contains the end-omission cells with least net two or three
(`low_entry_of_cell`).

The theorems quantify over every rank list and every placement of the two A
marks. Each exit is a literal path of one or two cuts at actual C marks, and
every packet on it is strict for the companion lengths
(`Exit.strict_rank_lowering`, `exists_strict_rank_lowering_exit`).

The proof is one residue-rotation lemma, applied to the integer tilted walk
\(T(x)=K\,S(x)+(e-2)\,x\). It does not split on the centre length below the
bound, and it uses no mark tie-break. The written case analyses of
[the net-three note](bh-permanent-two-net-three-2026-11-29.md) are still
correct. For these cells they are no longer needed.

**Residual.** Least net \(4\le e\le6\) with a centre beyond the bound is not
covered. There, two-step exits can fail. A replay with \(e=4\) and \(L=202\)
has no exit of depth at most two, but it has one of depth three that uses a
\(T\to T\) drain move.

| Endpoint | Content |
| --- | --- |
| `no_two_window_walk` | the rotation lemma: threshold \(c\), gain \(d\ge0\), and high residues in \((M,G)\) |
| `exists_return_of_least` | the tilted rotation for least net \(e\ge2\) under the size condition |
| `exists_admissible_exit` | interval selection whenever some omission has net \(\le3\) |
| `Exit.bounds` | excess in \([0,2]\), counter in \([0,s]\), rank below \(10s+9\) |
| `Exit.literal_path` | one or two literal C-mark cuts from \(Q_1(2,s)\) to the exit chart |
| `Exit.strict_rank_lowering` | rank decrease and strict `OverlapReach` for every admissible exit |
| `exists_lengths` | companion lengths for every rank list, via the shared `exists_companion_lengths_of_incidence` |
| `calibration_*` | a net-three cell with no direct exit, checked by `decide` |
| `residual_*` | a list with every omission of net \(\ge4\), exiting by a net-five return and by the tilted net-four return |

## Source decision

The route, its chart conventions and its prior art are those of the
[net-three note's source decision](bh-permanent-two-net-three-2026-11-29.md#source-decision).
That note covers Minervino–Thuswaldner, Akiyama–Lee and Barge–Štimac–Williams,
and it decided to proceed with the cut-to-occurrence interpretation. The only
new ingredient is combinatorial: windows of two lengths, \(K\) non-increasing
and \(G\) gaining \(d\), force a residue orbit of \(K\) modulo \(G\). This is
the two-period reasoning behind Fine and Wilf, *Uniqueness theorems for
periodic functions*, Proc. AMS 16 (1965). It is used here as an inequality
version on a bounded interval, with no periodicity claimed. Decision: proceed.
Novelty is restricted to this specialization and its literal composition.

## Work shown

### Assumptions and hypotheses

A rank is `C A^a B^b`. A list \(R=(a_i,b_i)_{i=1}^{L}\) gives
\[
W=B\,(C A^{a_1}B^{b_1})\cdots(C A^{a_L}B^{b_L})\,C,\qquad
\sigma=(A\mapsto B,\ B\mapsto C,\ C\mapsto W).
\]
The weight of rank \(i\) is \(w_i=b_i-1\ge-1\). Write \(S(k)=\sum_{i\le k}w_i\)
and \(A(k)=\sum_{i\le k}a_i\). The C mark \(k\in[0,L]\) has prefix vector
\((A(k),\,1+k+S(k),\,k)\). Mark \(0\) is the initial C.

`Standing R s` assumes:

- \(s\ge12\) and \(L\ge s\);
- \(A(L)=2\) and \(S(L)=2\), so \(W\) has counts \((2,r+2,r)\) with \(r=L+1\);
- at most nine B-free ranks.

The hypothesis \(L\ge s\) replaces the earlier \(L\ge s-1\). It excludes only
\(L=s-1\), where every omission has net two and no gap exists. The companion
geometry \(L=2(s-2)+C\) with \(C>0\) gives \(L\ge 2s-3\).

The cell hypothesis is \(\min(\mathrm{om}(0),\mathrm{om}(j))\le3\), where
\(j=s-1\). The two arguments are the suffix and prefix end omissions. The
omission with prefix \(p\le j\) is
\[
\mathrm{om}(p)=S(p)+S(L)-S(K+p),\qquad K=L-j .
\]
The A marks may sit anywhere, including both in one rank. Nothing about the
centre length is assumed.

The chart conventions and the rank \(10t+5f+4-a\) are those of the net-three
note. `qRank` is shared with `BHCompanionNetThree`, now public.

### Derivation / reduction

**Rotation lemma.** Let \(G\ge2\), \(K\ge1\), \(K+M\le L\) and \(d\ge0\).
Assume:

- \(S(0)+d>c\) and \(S(K)\le c\);
- \(S(r)>c\) for every \(r\) with \(M<r<G\);
- \(S(K+x)\le S(x)\) for \(x\le M\);
- \(S(x)+d\le S(x+G)\) whenever \(x+G\le L\).

Then there is a contradiction.

*Proof.* Call \(y\) low when \(S(y)\le c\). A low \(y\le L\) has a low
\(y\bmod G\), and if \(y\ge G\) then even \(S(y\bmod G)\le c-d\), because at
least one \(G\)-window is crossed. A low residue lies in \([0,M]\), so
\(K+r\le L\) is low and \((r+K)\bmod G\) is low. By induction every
\((i+1)K\bmod G\) is low.

At \(i=G-1\) the residue is \(GK\bmod G=0\). It is reached from
\(y=K+r\equiv0\), and \(y\ge K\ge1\) forces \(y\ge G\). So
\(S(0)\le c-d\), which contradicts the first assumption. ∎

**Tilted rotation.** Let \(e=\mathrm{om}(p)\ge2\) be least, \(\delta=e-2\), and
\(T(x)=K\,S(x)+\delta x\). Suppose every \(G\)-gap has net \(\ge3-e\). Apply the
lemma to \(T\) with \(M=j\), \(c=0\) and \(d=K(3-e)+\delta G\).

- **Gain:** \(d>0\) is exactly the size condition.
- **Value at \(K\):** \(\mathrm{om}(0)\ge e\) gives \(S(K)\le2-e\), so
  \(T(K)=K(S(K)+\delta)\le0\).
- **Omission windows:** \(\mathrm{om}(x)\ge e\) gives \(S(K+x)\le S(x)-\delta\),
  so \(T(K+x)\le T(x)\) for \(x\le j\).
- **Gap windows:** a \(G\)-gap of net \(\ge3-e\) gives
  \(T(x+G)-T(x)\ge K(3-e)+\delta G=d\).
- **High residues:** these are the \(\delta\) residues \(j<r<G=j+\delta+1\).
  There \(S(r)\ge S(j)-(r-j)\ge e-\delta=2\), using \(\mathrm{om}(j)=S(j)\ge e\)
  and steps \(\ge-1\) (`net_lower`). So \(T(r)\ge2K>0\).

For \(e=2\) the size condition reads \(-K<0\), and for \(e=3\) it reads
\(0<G\). These are the earlier net-two and net-three cases.

**Selection.** Take \(p\) minimizing \(\mathrm{om}\) over \([0,j]\). If
\(\mathrm{om}(p)\le1\), the exit is direct. Otherwise, some omission of net
\(\le3\) forces \(e=\mathrm{om}(p)\in\{2,3\}\), and the tilted rotation
applies. The two exits are:

- `direct p`: \(p\le j\) and \(\mathrm{om}(p)\le1\);
- `viaReturn e p v`: \(e\ge2\), \(\mathrm{om}(p)=e\),
  \(v+s+e-2\le L\) and \(S(v+s+e-2)-S(v)\le2-e\).

**Rank.** A window with \(d\) B-free ranks has net at least \(-d\). This is
because \(k\mapsto S(k)+\#\{\text{B-free ranks}\le k\}\) is monotone. Hence
\(\mathrm{om}(p)\ge-9\), gap nets are at least \(-9\), and A counts lie in
\([0,2]\).

- `direct`: the result is \(T_1(2+a',\,s-1+e)\) with \(e\le1\).
- `viaReturn`: the result is \(Q_1(2+p',\,s+e-3-a'+w)\) with \(e+w\le2\). Its
  counter lies in \([s-12,\,s-1]\subseteq[0,s-1]\).

Both ranks are below \(10s+9\).

**Literal cuts.** Cutting \((C,C,u)\) at top mark \(i\) and bottom mark \(k\)
gives \((C,C,\,Mu+P(k)-P(i))\), where \(M(x,y,z)=(2z,\,x+(r+2)z,\,y+rz)\).

- **Entry**, with \(i=K+p\), \(k=p\): sends \(Q_1(2,s)\) to
  \(T_1(2+a',\,s-1+e)\).
- **Return**, with gap length \(\ell=s+e-2\), \(i=v+\ell\), \(k=v\): sends
  \(T_1(2+a',\,\ell+1)\) to \(Q_1(2+p',\,\ell-1-a'+w)\).

`gap_cut` proves the return for every \(\ell\).

**Strictness.** The cubic \(X^3-rX^2-(r+2)X-2\) has a root
\(\beta\in(r+1,r+2)\). Put \(\gamma=\beta^2-(r+1)\beta-1\); then
\(\gamma(\beta+1)=1\), so \(0<\gamma<1\). For \(2\le x\le4\) and
\(0\le t\le r\), both \(T_1(x,t)\) and \(Q_1(x,t)\) satisfy \(|\ell|<\beta^2\)
for the length functional \(\ell\). `overlap_reach_of_literal_path` propagates
strictness back to the root.

### Evidence and replay

```sh
cd proof/PscVerif
lake build PscVerif.BHNineDeficitSelection      # warning-free
lake build PscVerif && lake env lean ProofBankAudit.lean   # full axiom audit
cd ../.. && python3 tools/make_proof_bank.py --check
```

The module compiles with no warnings. An axiom audit of every declaration in
the module reports only `propext`, `Classical.choice` and `Quot.sound`. The
full-library audit passed at the net-three revision with 22,532 declarations;
CI reruns it from clean sources. The proof bank is regenerated.

The cubic-root construction is shared through
`exists_companion_lengths_of_incidence`. That lemma covers any incidence that
acts as the companion matrix of trace \(r\).

Exploratory searches preceded the formalization; they are evidence of nothing
beyond guiding the statement.

- **Annealing.** Simulated annealing over standing sequences with
  \(s\in\{12,\dots,16\}\) and centre lengths from \(1\) to \(3s\) used the four
  route types of #664: width-\(j\) and width-\(u\) direct, net-two return and
  net-three return. It found no exit-free sequence with least end net two or
  three. Its targeted runs with least end net four produced the residual
  family below.
- **Interval bound propagation.** For \(3\le j<30\) and \(1\le C<50\), with
  either end equal to two, propagation refuted "all \(s\)-gaps have net
  \(\ge1\)". The traces suggested the threshold-and-gain form of the lemma.

### Negative controls

- **Residual list.** `residual` has \(s=12\), \(L=30\), centre length ten,
  nine B-free ranks and eleven surplus units.
  - `residual_no_low_entry` proves that every width-11 omission has net
    \(\ge4\), so `exists_admissible_exit` does not apply.
  - `residual_return` exhibits a net-five suffix entry followed by a gap of
    \(15\) ranks of net \(-3\).
  - `residual_return_of_least` obtains a net-four return from the tilted rotation,
    since \(19<28\).

  **Correction to the previous revision of this note.** That revision called this
  list "sharp: no exit of either kind". This was true only for entries of net at
  most three. Exits with \(e\ge4\) exist.
- **Long centre needs depth three.** Independent exact reconstruction and replay (December 2): [signed drain follow-up](bh-nine-deficit-signed-drain-2026-12-02.md). The original exploratory rank list was not preserved; the replacement reproduces the same signed-chart depth bound. Take \(s=12\) and \(L=202\). The prefix and
  suffix rise by four in their last four ranks. The middle carries nine single
  deficits and three single surplus units fifteen ranks apart. Both A's sit on
  surplus ranks in the middle.
  - Every omission has net exactly \(4\), and every \(14\)-gap has net
    \(\ge-1\), so no return of depth two exists. The size condition fails, since
    \(191\cdot1\ge2\cdot14\).
  - A breadth-first replay of the chart moves derived from the literal cut
    formula, with track swaps allowed, confirms that no exit of depth \(\le2\)
    exists. It finds a depth-three exit: \(Q(2,12)\to T(15)\to T(14)\to Q(11)\),
    using a \(T\to T\) gap of \(t\) ranks. That move sends \(T(2+a,t)\) to
    \(T(2+p,\,t-1-a+w)\).
  - Before the A's were moved, the same list had a depth-two exit through an entry
    that omits an A.
- **No direct exit in the net-three cell.** `calibration_no_direct`
  (\(s=12\), \(L=28\), both A's in rank 25) shows that every exit there must use
  a return.
- **Zero gaps do not lower rank after net three.**
  `unmarked_zero_gap_preserves_rank` explains the asymmetric gap condition
  \(w\le2-e\). After net two a zero gap lowers the counter by one plus the
  omitted marks, because the entry counter is \(s+1\) rather than \(s+2\).

### Non-claims / remaining gaps

- **Residual.** Least omission net \(e\in\{4,5,6\}\) with a centre beyond the
  size bound is not covered. Two-step returns can fail there, as the \(L=202\)
  example shows. The \(T\to T\) drain move is derived from the literal formula
  but not formalized. A uniform drain lemma, of the averaging-plus-budget type,
  is the next target.
- The finite traces of the other nine-deficit cells are not formalized.
- **Scope of the step.** The result is one rank-lowering step from
  \(Q_1(2,s)\). Iterating to a terminal chart, other starting charts, and
  end-to-end permanent-two BH remain open.
- Universal BH (#139), residual A1′ (#138), one-seed productivity (#84) and
  general C4 (#461) keep their recorded scopes. No claim status changes.
