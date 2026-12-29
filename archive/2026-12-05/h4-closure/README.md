# H4: ordinary hull and Barge–Diamond rational Čech cohomology

**Status:** written identification and closure route, archived research note. **Not a new Lean closure, independent human review, or proof-bank/claim-ledger promotion.** The analysis concerns the actual `LocalHull S` with the ordinary local topology, not the exact-agreement metric. The earlier local H4 candidate source and logs were not recoverable after the executor interruption; this revision preserves the proof and the remaining obligations, not those missing source files. Current reviewed base: `ee096d1dc5621d94254790148fea129173d55afe` (merge of #692; tree `fb0224f1f0365fcf45fd089a195023a4ed40536e`). Earlier development used `ba108452ac5243fab864c19b259f17671d007c70` after #689.

See the [H4 foundation archive](../../2026-12-02/h4-foundation/README.md), [research path §§10–12](../../../docs/c4-rank-two-research-path-and-foundations-2026-11-30.md), and [literature stop/go note](../../../docs/h4-ordinary-hull-stop-go-2026-12-05.md).

## 1. Exact H4 statement

Let S be the repository's LengthSubst on a finite nonempty alphabet α, with positive lengths ℓ and β > 1. Assume a common primitivity level: every letter occurs as an actual placed tile in every level-e supertile, for one common e. Assume bijective literal inflation on the legal hull (the recognizability input). The finite expanding length substitution has a nonempty hull by `Psc.PeriodicPartnerHull.LengthSubst.hull_nonempty` (module `PeriodicPartnerHullNonempty`); the written argument also uses `localHull_compactSpace` and ordinary local Hausdorffness, with `inflateHomeomorph` under the same bijectivity input. Decidable equality and finite carriers are supplied classically. The common primitivity level is exactly the placed-occurrence hypothesis of `window_occurs`, i.e. `∃ e, ∀ a c, ∃ t, (a,t) ∈ S.supertile c e`. Let Ω be LocalHull S, Φ its inflation homeomorphism, and D = ofSubst S, whose flap language is exactly legalSeams S.

$$
\boxed{\check H^1(\Omega;\mathbb Q)\ \cong_{\mathbb Q}\ \operatorname{BDH1}(D)}
$$

The isomorphism intertwines inflation pullback with the stationary direct-limit endomorphism induced by bdH1Map D. Neither Pisot contraction nor the existence of twins is needed for this topological identification. For primitive aperiodic substitutions recognizability is supplied by the published theory; the Lean endpoint must still retain the explicit bijective-inflation hypothesis until general recognizability is bound in the repository.

## 2. Actual graph and inverse limit

### 2.1 Open-collar quotient

Choose m = minₐ ℓ(a), r = m/(4β), δ = βr = m/4. Then 0 < r < δ and 2δ < ℓ(a) for every letter. Define T ∼ᵣ U if exactly the same labelled placed tiles meet (-r,r). Let Kᵣ be this quotient of Ω, and p its quotient projection. The relation is closed in ordinary local topology: given a tile of T meeting the open collar, select a point of its support in the collar with positive distance from the collar endpoints. A converging pair of collar-agreeing tilings, expressed by small translations and large exact windows, transfers that tile to arbitrarily small offsets in U. A fixed label with positive length has separated distinct starts in a tiling, so arbitrarily small offsets imply exact membership. Repeat with the pair swapped. Thus Kᵣ is compact Hausdorff by closed-equivalence-relation quotient; p is continuous, onto, and has precisely the exact open-collar fibres.

### 2.2 Realize every edge, and only the specified edges

For a letter a the tile cell is [r, ℓ(a)−r] with coordinate x. Its collar patch is the singleton {(a,−x)}. For a legal seam ba the flap cell is [−r,r] with coordinate u. For −r < u < r its collar patch is exactly {(b,−u−ℓ(b)),(a,−u)}. At u=−r only the left tile meets the open window, at its coordinate ℓ(b)−r; at u=r only the right tile meets the window, at coordinate r. These are the graph identifications bdSrc and bdTgt. No other identifications occur: the singleton identifies label and start, and in a two-tile patch the strictly ordered starts identify both labels and the common cut. This also distinguishes an aa flap from its tile cell.

Every legal seam has a witness in a literal finite supertile. A hull tiling contains a supertile of any chosen level (existing contains_supertile_of_level). The common primitivity level places any prescribed parent letter inside that supertile, so inflation gives a translated copy of the prescribed legal patch. Hence each tile and each legal flap admits an actual anchored hull tiling; translation parametrizes its entire closed interval continuously. Conversely the unique tile at the origin either covers the open collar or has a left or right boundary in it. Since every tile length exceeds 2r, at most one boundary is inside; the adjacent tile exists and the pair is a legal seam. The finitely many closed intervals therefore map continuously and surjectively to Kᵣ, with exactly the stated endpoint equivalence. Their quotient is compact and Kᵣ Hausdorff, so the induced bijection is a homeomorphism. This proves that the collar quotient is the actual finite Barge–Diamond graph, not a graph with an enlarged flap-closed language.

### 2.3 Geometric bonding and the ordinary hull

Agreement on (-r,r) inflates to agreement on (-βr,βr). Since β>1, pΦ descends to a unique continuous onto F: Kᵣ→Kᵣ with Fp=pΦ. Set J(T)ₙ=p(Φ⁻ⁿT). These coordinates are compatible, each stage map is onto, and J is continuous in the product-subspace topology. Equal inverse histories imply agreement at radius βⁿr at level zero for every n, so actual placed tile sets agree everywhere. For a compatible history (xₙ), the nonempty closed fibres {T | p(Φ⁻ⁿT)=xₙ} are nested. Compactness gives a common point. Thus J is a continuous bijection from compact Ω to the Hausdorff inverse-limit subspace and hence a homeomorphism.

$$
\Omega\ \simeq_{\mathrm{homeo}}\ \varprojlim(K_r,F),\qquad
J(\Phi T)=(FJ(T)_0,J(T)_0,J(T)_1,\ldots).
$$

## 3. Rational Čech cohomology and continuity

Define Čech H¹ by the direct limit over all finite indexed open covers. For a cover A=(Uᵢ), a normalized rational degree-one nerve cocycle is an ordered-pair function cᵢⱼ, zero if Uᵢ∩Uⱼ is empty, satisfying cᵢⱼ+cⱼₖ=cᵢₖ whenever Uᵢ∩Uⱼ∩Uₖ is nonempty. Repeated indices enforce cᵢᵢ=0 and antisymmetry. Divide by coboundaries pⱼ−pᵢ on overlapping pairs. A refinement label map pulls cocycles back; two choices r,s give the same quotient map because their difference on a pair is the coboundary of the vertex potential c(s(i),r(i)). This establishes the bona fide cover colimit, not a definition tailored to the desired answer. Pullbacks along continuous functions respect identity/composition; onto pullbacks preserve all intersections and hence give nerve isomorphisms.

Let qₙ=pΦ⁻ⁿ. For every open cover of Ω and every point x, the closed nested fibres qₙ⁻¹{qₙx} intersect in {x}. Compactness implies that eventually one fibre lies inside a chosen cover member about x. Since qₙ is a closed surjection from compact Ω to Hausdorff Kᵣ, the complement of the image of the complement of the chosen member gives an open stage neighborhood whose entire pullback lies inside it. Take a finite subcover of these pulled-back neighborhoods, then move them all to a common stage N by the appropriate iterates of F. Surjectivity of q_N ensures they genuinely cover Kᵣ. This common stage may be chosen above any specified index.

Consequently the canonical map from the stationary direct limit of Čech H¹(Kᵣ) to Čech H¹(Ω), obtained from the qₙ pullbacks, is onto: any cover class is represented after refinement in a stage pullback nerve. It is also one-to-one. A stage class vanishing on Ω vanishes on some finite finer hull cover by exactness of the directed colimit. Refine that cover from a later Kᵣ stage. Because q_N is onto, the refinement labels descend to the corresponding later-stage cover and the pulled-back nerve map is injective. The class therefore vanishes at that finite stage, precisely the zero relation of the stationary direct limit. This is the essential injectivity half, not an assumption of Čech continuity.

$$
\check H^1(\Omega;\mathbb Q)\ \cong\
\varinjlim\bigl(\check H^1(K_r;\mathbb Q),F^*\bigr).
$$

## 4. Finite graph cellular comparison and naturality

### 4.1 Cohomology of the realized graph

Subdivide each oriented interval at private internal points so that the resulting simplicial graph has no loops or parallel simplicial edges. Parallel original tile/flap cells remain different paths through distinct internal vertices. For a sufficiently fine subdivision, take the open stars of its vertices (interiors of incident subdivided edges together with the vertex). In each original interval the preimages of these stars are relatively open; the quotient endpoint identifications give the graph topology and hence the stars are open. The stars cover the graph; two different ones intersect exactly when their vertices are joined by a subdivided edge, and three distinct ones do not meet. Thus its nerve is the subdivided graph, with the rational degree-one cocycle space identified with arbitrary oriented edge weights. Coboundaries are exactly endpoint-potential differences.

The star covers of iteratively finer subdivisions are cofinal. Indeed the finite interval graph is a compact metrizable graph; the maximum diameter of the stars tends to zero under successive equal subdivisions, by uniform continuity of the finitely many interval parametrizations. A star about an original vertex uses only finitely many incident portions, all converging to that vertex. The Lebesgue number of any finite open cover then gives a sufficiently fine star refinement. One can equally use finite interval pullbacks of a cover and a common mesh bound. No triangulation of the infinite hull is required.

The quotient cohomology of a subdivided graph identifies with that of the original graph by summing the weights along each oriented edge's chain. On gradients this telescopes. Any original weight can be represented by placing it on one segment and zero on the others. If the summed weights form an original gradient, extend its potential along the original edge by the successive prefix sums of the subdivided weights; the last endpoint value agrees exactly. Thus the kernel is exactly the gradients. These maps respect common refinements: choosing the endpoint label of a new subdivision vertex maps one small segment to the old oriented segment and the other segments to a vertex; summing preserves the old weight. Choice independence follows from the nerve contiguity lemma.

$$
\check H^1(K_r;\mathbb Q)\ \cong\
(\mathbb Q^{E(D)})/\operatorname{range}(\delta_D)=H^1_{\rm graph}(D).
$$

### 4.2 Use the geometric map for the inverse limit, a homotopic cellular map for cohomology

On a tile cell a define h_a on [r,ℓ(a)−r] as the affine map from [δ,ℓ(a)−δ] onto [r,ℓ(a)−r], clamped to the two endpoint values outside that middle interval. On every flap h is the identity. The endpoint-fixed interpolation (1−t)x+t h_a(x), identity on flaps, gives a continuous homotopy from identity to h: it respects each glued endpoint and descends through the quotient of the finite compact cell domain times the compact parameter interval. The latter surjection is a quotient map because its target is Hausdorff. Put G=h∘F. The inverse limit remains the one of F, not the inverse limit of G.

For the Čech pullbacks of homotopic maps, take any finite target cover and a class at that cover. At a fixed homotopy parameter value, compactness of the source gives finitely many product rectangles contained in target-cover preimages; intersect their parameter neighborhoods. The chosen source-cover labels then work simultaneously at each nearby parameter value, so the class pulls back to the same nerve representative. The pullback class is locally constant in the connected parameter interval, hence constant. Therefore F* = G*. This argument is already compiled as a general connected-parameter theorem for the actual cover-colimit definition.

On an input tile a, inflation gives the literal placed word σ(a); the scaled origin travels monotonically from δ to βℓ(a)−δ along that word. Because 2δ is below every child length, the clamping h fills the whole first and last shortened tile cores and leaves each internal flap traversed once in its positive orientation. In the one-letter-image case both endpoint collapses apply to the same core and still traverse it once. Thus G maps the tile cell over the sequence of its substituted tile cells and every intervening legal seam, without extraneous flaps. For an input flap ba, the scaled coordinate runs from −δ to δ around the boundary between last(σ b) and first(σ a). No other boundary is reached, and h collapses the two outer tile tips. The entire corresponding output flap is traversed once. At a start/end vertex, the image is the corresponding start/end of the first/last child. These are exactly the cochain maps bdMap₀ and bdMap₁, including all internal and transient flap terms.

To see naturality at the nerve level, choose a sufficiently fine target subdivision, then subdivide each input interval at the isolated preimages of target vertices and at the endpoints of any constant preimage intervals (including the ends of constant pauses). Each resulting piece of G is a positively oriented affine traversal of one target segment, or a constant vertex. Its domain star maps into the star of its image vertex, so that choice is a refinement label for the pulled-back target cover. Pullback on nerve weights reads the target weight for a positively traversed segment and zero for a collapsed piece. Summing along each original oriented edge gives exactly the path sums just described. Finer common subdivisions do not change these quotient classes by the subdivision equivalence. Hence the graph identification θ intertwines F* with bdH1Map D.

$$
\theta\circ F^*=\theta\circ G^*
=\operatorname{bdH1Map}(D)\circ\theta.
$$

## 5. Assembly of H4 and the consequence for H3

The stationary direct limits of the two conjugate linear endomorphisms are naturally linearly equivalent. Combining the already proved inverse-limit Čech comparison with θ yields the stated H4 isomorphism. Equivariance follows from qₙΦ=qₙ₋₁ for n≥1 and q₀Φ=Fq₀. The stage transition gives the same action on the colimit at every depth.

$$
\check H^1(\Omega;\mathbb Q)\ \cong\
\varinjlim(H^1_{\rm graph}(D),\operatorname{bdH1Map}D)
=\operatorname{BDH1}(D).
$$

With the separately compiled H3 hypotheses (connected eventual flap graph, injective incidence transpose, and connected full complex—primitivity supplies the latter via `ofSubst_connected`), dim Čech H¹ = |α| + β₁(ER). For α=Fin 3 the dimension is 3 + β₁(ER). Theorem R's cycle/dimension equivalence can then be read in actual hull cohomology under the same hypotheses. This does not establish C4, the twin construction or universal PSC.

## 6. Verification boundary and continuation

The preceding sections are a **written** proof under their stated hypotheses. Source-bound H4 closure remains open in the repository. The prior interrupted local run at `ba108452ac5243fab864c19b259f17671d007c70` reported 2,240 prerequisite build jobs and successful compilation of the following exploratory modules. This is a *historical observation*, not a receipt for this revision: their source bytes and logs were not recovered. None of these module names is a new imported or audited endpoint in this PR.

| Historical candidate | Intended checked layer |
| --- | --- |
| H4Topology | compact closed quotient, separating inverse histories, cofinal stages |
| H4Collar | actual open-collar equivalence, geometric bonding |
| H4Graph | realized legal tile/flap graph with exact quotient fibers |
| H4CechNerves | independent finite-cover definition and refinement |
| H4CechMaps | pullback and onto nerve comparison |
| H4CechContinuity | both directions of Čech continuity |
| H4Homotopy | connected-parameter invariance |
| H4Subdivision | graph cochain path-sum equivalence |

The original [foundation sources](../../2026-12-02/h4-foundation/) remain unchanged and can be replayed with the existing [foundation candidate workflow](../../../.github/workflows/h4-foundation-candidate.yml). On the reviewed base, a local re-elaboration of the three unmodified archived sources, reusing pinned prerequisite objects from the same base, passed all 18 named axiom checks with only `propext`, `Classical.choice`, and `Quot.sound`. The exact source digests, dependency commits, axiom lines, and finite-calibration output are in [foundation-baseline.txt](foundation-baseline.txt). This was not a new clean prerequisite build; the existing workflow describes the full fresh replay. It is a foundation check, **not** a kernel check of the written proof in this file. The independent archived calibration can be replayed with

```sh
python3 archive/2026-12-02/h4-foundation/replay_h4.py | diff -u archive/2026-12-02/h4-foundation/replay.expected.txt -
./tools/verify_all.sh provenance
```

No new executable mathematical machinery is introduced. The existing calibration is exploratory only; no Python result is a canonical kernel certificate. Mojo remains the canonical executable language.

### Exact next kernel obligation

Reconstruct the earlier candidate modules from inspectable source and verify them against the pinned dependency chain. In particular, do not assume H4 as an input to its own proof: construct the stage linear equivalence and the commuting square
$$
\theta:\check H^1(K_r;\mathbb Q)\overset{\sim}{\longrightarrow}H^1_{\mathrm{graph}}(D),\qquad
\theta F^*=\operatorname{bdH1Map}(D)\theta .
$$
Prove the finite graph's cofinal open-star nerve realization and the explicit tip-collapse path comparison of §4. With the actual Čech continuity equivalence, `Module.DirectLimit.congr` (commutation extends to powers) yields the H4 endpoint. Require fresh exact-source and complete named axiom receipts, with refusals for missing or duplicate receipts, before any governed registration. Retain the original geometric F for the inverse limit, G only for cohomology.

### Negative controls and non-claims

- One-letter doubling: `doubling_not_injective` forbids selecting unique desubstitution without recognizability.
- Enlarged flap-closed languages may include illegal edges; the graph must use exactly `legalSeams S`.
- At the collar endpoint a tile touching only the open window boundary is excluded. Repeated labels and every distinct legal flap retain their geometric identity.
- Homotopic maps need not have homeomorphic inverse limits (identity and constant maps on an interval).
- Every internal flap term, even if transient in the eventual range, remains in `bdMap₁`; no replacement by incidence alone.
- Disconnected ER or singular incidence must not be passed to the simple dimension formula. The general H3 formula remains separate.
- No actual twins or C4, R(4), PSC closure, no assertion of general recognizability, no governed proof claim change. No independent review yet.

## Primary literature and scope

- [Anderson and Putnam, Topological invariants for substitution tilings and their associated C*-algebras (1998)](https://doi.org/10.1017/S0143385798100457), for the stationary inverse-limit approach and border-forcing distinction.

- [Barge and Diamond, Cohomology in one-dimensional substitution tiling spaces (2008), §3, Lemma 2 and Corollary 3](https://arxiv.org/abs/math/0702669), for the short tile/flap graph and cellular approximation. H4 is an identification with this known theorem, not a novelty claim.

- [Barge, Diamond, Hunton and Sadun, Cohomology of substitution tiling spaces (2010), Theorem 2 and Corollary 3](https://arxiv.org/abs/0811.2507), for expanding point collars and the distinction between geometric inverse limits and cohomological cellular replacements.
