/-
# Theorem E and Theorem R (items 1–3) on the legal hull

The remaining Lean items of the roadmap's parity row are the concrete twin and original-hull
identifications, the complete periodic range from Theorem E, and the signed-factor inputs of
Lemma S+.  This module does the middle one on the actual hull of a ternary length
substitution.  It proves Theorem E of `docs/c4-nonunit-twin-endpoint-2026-11-21.md` in both
orientations, and from it items 1–3 of Theorem R of
`docs/c4-nonunit-rank-two-residue-2026-11-21.md` with the parity conclusion.

Proved here, on the hull:
* `leftBranchExistence`: distinct left-asymptotic tilings have a first common left ray,
  ending at different start labels (the mirror of `branchExistence`);
* `left_periodic_ray`: periodic tilings ending with the same tile at `0` agree on `(-∞, 0)`;
* `seam_tiling`: every eventual edge `ba` is realized by a periodic tiling with that seam at
  `0` (from the fixed-tiling classification);
* `theoremE_right`, `theoremE_left`: an injective endpoint map leaves at most one periodic
  letter on the opposite side;
* `theoremR`: both endpoint maps are non-injective with two periodic letters each, all four
  seams are legal, the traces and the determinant are even, and `χ_M ≡ X³` or `X(X+1)²`
  modulo two.

Named inputs, not proved:
* `Twin`: the twin involution of Corollary T2 (Barge, Lemma 13): free, commuting with
  inflation, carrying exact right- and left-asymptotic pairs to such pairs (the note derives
  this from continuity and (R3)), and vertex-disjoint at the origin (Corollary V);
* `EventualRange`: every periodic letter lies on an eventual edge (Lemma 7(2) of the
  (F)-class note), and the cycle bound `|L| + |R| ≤ |E|` (Theorem H3 with Lemma 7(3)).

The twin is not constructed, and Lemma S+ (item 4) is not touched.

Source decision: `docs/c4-hull-theorem-r-stop-go-2026-11-30.md`.
-/
import PscVerif.PeriodicPartnerFixedPointClassification
import PscVerif.PeriodicPartnerTwinEndpoint

namespace Psc.PeriodicPartnerHull

open Function Set Psc.PeriodicPartnerDynamics Psc.PeriodicPartnerReflection
  Psc.PeriodicPartnerSelection
open LengthSubst

namespace LengthSubst

variable {α : Type*} {S : LengthSubst α}

/-! ## Left branches and left rays on the hull -/

/-- Distinct left-asymptotic tilings branch: they agree on `(-∞, y)` and start with
different tiles at `y`. -/
theorem leftBranchExistence {T U : S.Hull} (hne : T ≠ U) (hA : LeftAsymptotic AgreeLeft T U) :
    ∃ y b c, LeftBranchAt AgreeLeft StartsAt T U y b c := by
  classical
  obtain ⟨r, hr⟩ := hA
  let D : Set ℝ := {x | ∃ p : α × ℝ, ¬ (p ∈ T.1 ↔ p ∈ U.1) ∧ x = p.2}
  have hD : D.Nonempty := by
    by_contra he
    exact hne (Subtype.ext (Set.ext fun p => by
      by_contra hp
      exact he ⟨p.2, p, hp, rfl⟩))
  have lower : ∀ x ∈ D, r ≤ x := by
    rintro x ⟨p, hp, rfl⟩
    exact le_of_not_gt fun h => hp (hr p ⟨p.2, ⟨le_rfl, by linarith [S.ℓ_pos p.1]⟩, h⟩)
  have bdd : BddBelow D := ⟨r, lower⟩
  set y := sInf D
  have agree : AgreeLeft T U y := by
    intro p ⟨z, hz, hzy⟩
    by_contra hd
    have := csInf_le bdd ⟨p, hd, rfl⟩
    exact absurd (hz.1.trans_lt hzy) (not_lt.mpr this)
  obtain ⟨p, ⟨hpT, hpy⟩, -⟩ := T.2.1 y
  by_cases hpU : p ∈ U.1
  · -- a common tile through `y` extends the agreement past `y`
    exfalso
    have hext : ∀ q : α × ℝ, ¬ (q ∈ T.1 ↔ q ∈ U.1) → p.2 + S.ℓ p.1 ≤ q.2 := by
      intro q hq
      by_contra hlt
      push Not at hlt
      by_cases hqy : q.2 < y
      · exact hq (agree q ⟨q.2, ⟨le_rfl, by linarith [S.ℓ_pos q.1]⟩, hqy⟩)
      · have hqp : q.2 ∈ S.supp p := ⟨le_trans hpy.1 (not_lt.mp hqy), hlt⟩
        have hqq : q.2 ∈ S.supp q := ⟨le_rfl, by linarith [S.ℓ_pos q.1]⟩
        apply hq
        constructor
        · intro hqT; exact ((T.2.1 q.2).unique ⟨hqT, hqq⟩ ⟨hpT, hqp⟩) ▸ hpU
        · intro hqU; exact ((U.2.1 q.2).unique ⟨hqU, hqq⟩ ⟨hpU, hqp⟩) ▸ hpT
    have hge : p.2 + S.ℓ p.1 ≤ y := le_csInf hD fun x ⟨q, hq, hx⟩ => hx ▸ hext q hq
    linarith [hpy.2]
  · -- the tile of `T` through `y` differs, so it starts at `y`, and so does `U`'s
    have hpD : p.2 ∈ D := ⟨p, fun h => hpU (h.mp hpT), rfl⟩
    have hpy' : p.2 = y := le_antisymm hpy.1 (csInf_le bdd hpD)
    obtain ⟨q, ⟨hqU, hqy⟩, -⟩ := U.2.1 y
    have hqT : q ∉ T.1 := fun hqT => hpU ((T.2.1 y).unique ⟨hpT, hpy⟩ ⟨hqT, hqy⟩ ▸ hqU)
    have hqD : q.2 ∈ D := ⟨q, fun h => hqT (h.mpr hqU), rfl⟩
    have hqy' : q.2 = y := le_antisymm hqy.1 (csInf_le bdd hqD)
    refine ⟨y, p.1, q.1, agree, ?_, ?_, ?_⟩
    · show (p.1, y) ∈ T.1; rw [← hpy']; exact hpT
    · show (q.1, y) ∈ U.1; rw [← hqy']; exact hqU
    · intro hpq
      apply hpU
      have : p = q := Prod.ext hpq (hpy'.trans hqy'.symm)
      exact this ▸ hqU

/-- Periodic tilings ending with the same tile at the origin agree on `(-∞, 0)`. -/
theorem left_periodic_ray [Nonempty α] (hβ : 1 < S.β) {T U : S.Hull} {b : α}
    (hT : T ∈ periodicPts (inflateH (S := S))) (hU : U ∈ periodicPts (inflateH (S := S)))
    (hbT : (b, -S.ℓ b) ∈ T.1) (hbU : (b, -S.ℓ b) ∈ U.1) : AgreeLeft T U 0 := by
  have hSeed : S.TilesOn (Ico (-S.ℓ b) (-S.ℓ b + S.ℓ b)) {(b, -S.ℓ b)} :=
    Psc.PeriodicPartnerFixedPointClassification.single_tilesOn S b (-S.ℓ b)
  rw [neg_add_cancel] at hSeed
  obtain ⟨n, hn, hTn, hUn⟩ := pairPeriodic_of_mem hT hU
  intro p ⟨z, hz, hneg⟩
  have hneg : z < 0 := hneg
  obtain ⟨k, hk⟩ :=
    pow_unbounded_of_one_lt (-z / S.ℓ b) (one_lt_pow₀ hβ (Nat.ne_of_gt hn))
  have hz' : -(S.β ^ (k * n) * S.ℓ b) ≤ z := by
    have : -z < S.β ^ (k * n) * S.ℓ b := by
      rw [← div_lt_iff₀ (S.ℓ_pos b), Nat.mul_comm k n, pow_mul]
      exact hk
    linarith
  have patch := S.tilesOn_inflate_iterate hSeed (k * n)
  rw [mul_zero, mul_neg] at patch
  obtain ⟨q, ⟨hq, hzq⟩, -⟩ := patch.2 z ⟨hz', hneg⟩
  have hiter : ∀ V : S.Hull, IsPeriodicPt (inflateH (S := S)) n V →
      S.inflate^[k * n] V.1 = V.1 := fun V hV => by
    rw [← Psc.PeriodicPartnerEvenTails.hull_iterate_val, Nat.mul_comm k n,
      (hV.mul_const k).eq]
  have hsubT := S.inflate_iterate_mono (singleton_subset_iff.mpr hbT) (k * n)
  have hsubU := S.inflate_iterate_mono (singleton_subset_iff.mpr hbU) (k * n)
  rw [hiter T hTn] at hsubT
  rw [hiter U hUn] at hsubU
  constructor
  · intro hpT
    exact ((T.2.1 z).unique ⟨hpT, hz⟩ ⟨hsubT hq, hzq⟩) ▸ hsubU hq
  · intro hpU
    exact ((U.2.1 z).unique ⟨hpU, hz⟩ ⟨hsubU hq, hzq⟩) ▸ hsubT hq

end LengthSubst

/-! ## Named inputs -/

open Psc.PeriodicPartnerFixedPointHull Psc.PeriodicPartnerFixedPointParity
  Psc.PeriodicPartnerFixedPointClassification

variable {S : LengthSubst (Fin 3)}

/-- The twin involution of Corollary T2, with the properties the endpoint step uses. -/
structure Twin (S : LengthSubst (Fin 3)) where
  ι : S.Hull → S.Hull
  involutive : Involutive ι
  free : ∀ T, ι T ≠ T
  commute : Function.Commute (inflateH (S := S)) ι
  right_asym : ∀ {T U}, RightAsymptotic AgreeRight T U → RightAsymptotic AgreeRight (ι T) (ι U)
  left_asym : ∀ {T U}, LeftAsymptotic AgreeLeft T U → LeftAsymptotic AgreeLeft (ι T) (ι U)
  vertex_disjoint : ∀ T, VertexAtOrigin EndsAt T → ¬ VertexAtOrigin EndsAt (ι T)

/-- The eventual range: every periodic letter lies on an eventual edge, and the cycle bound
of Theorem H3. -/
structure EventualRange (S : LengthSubst (Fin 3)) : Prop where
  left_vertices : (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).image Prod.fst =
    periodicLetters S.lastLetter
  right_vertices : (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).image Prod.snd =
    periodicLetters S.firstLetter
  cycle : (periodicLetters S.lastLetter).card + (periodicLetters S.firstLetter).card ≤
    (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).card

/-! ## Seam tilings -/

/-- The common period of all periodic letters. -/
abbrev N : ℕ := (Fintype.card (Fin 3)).factorial

/-- Every eventual edge is the origin seam of a periodic tiling. -/
theorem seam_tiling (hβ : 1 < S.β) {b a : Fin 3}
    (he : (b, a) ∈ eventualEdges S.lastLetter S.firstLetter (legalSeams S)) :
    ∃ T : S.Hull, T ∈ periodicPts (inflateH (S := S)) ∧ (b, -S.ℓ b) ∈ T.1 ∧ (a, 0) ∈ T.1 := by
  obtain ⟨hp, hleg⟩ := Finset.mem_inter.mp he
  obtain ⟨hb, ha⟩ := Finset.mem_product.mp hp
  have hs : (b, a) ∈ fixedSeams S.lastLetter S.firstLetter (legalSeams S) N :=
    Finset.mem_filter.mpr ⟨hleg, mem_fixedLetters.mp hb, mem_fixedLetters.mp ha⟩
  obtain ⟨T, hT⟩ := rel_surj hβ (Nat.factorial_pos _) (S := S) (.inr ⟨(b, a), hs⟩)
  exact ⟨T.1, ⟨N, Nat.factorial_pos _, T.2⟩, hT.1, hT.2⟩

/-- Two distinct elements of a finset filter with at least two members. -/
private theorem two_of_filter {E : Finset (Fin 3 × Fin 3)} {P : Fin 3 × Fin 3 → Prop}
    [DecidablePred P] (h : 2 ≤ (E.filter P).card) :
    ∃ e ∈ E, ∃ e' ∈ E, P e ∧ P e' ∧ e ≠ e' := by
  obtain ⟨e, he, e', he', hne⟩ := Finset.one_lt_card.mp h
  exact ⟨e, (Finset.mem_filter.mp he).1, e', (Finset.mem_filter.mp he').1,
    (Finset.mem_filter.mp he).2, (Finset.mem_filter.mp he').2, hne⟩

/-! ## Theorem E on the hull -/

/-- **Theorem E(2).**  An injective last-letter map leaves at most one left vertex. -/
theorem theoremE_right (hβ : 1 < S.β) (tw : Twin S) (hER : EventualRange S)
    (hg : Injective S.lastLetter) : (periodicLetters S.lastLetter).card ≤ 1 := by
  classical
  by_contra hL
  push Not at hL
  set E := eventualEdges S.lastLetter S.firstLetter (legalSeams S)
  have hcyc : (periodicLetters S.lastLetter).card + (periodicLetters S.firstLetter).card ≤
      E.card := hER.cycle
  -- a right vertex `a` with two edges `ba`, `b'a`
  have hswap : (E.image Prod.swap).image Prod.snd = E.image Prod.fst := by
    ext x; simp
  have hswap' : (E.image Prod.swap).image Prod.fst = E.image Prod.snd := by
    ext x; simp
  have hcard : (E.image Prod.swap).card = E.card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  obtain ⟨a, ha⟩ := Psc.PeriodicPartnerTwinEndpoint.exists_left_vertex_of_degree_two
    (E.image Prod.swap) (by rw [hswap, hER.left_vertices]; omega)
    (by rw [hswap, hswap', hcard, hER.left_vertices, hER.right_vertices]; omega)
  obtain ⟨e, he, e', he', h1, h2, hne⟩ := two_of_filter ha
  obtain ⟨⟨b, a₁⟩, hb, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨⟨b', a₂⟩, hb', rfl⟩ := Finset.mem_image.mp he'
  simp only [Prod.swap_prod_mk] at h1 h2 hne
  obtain rfl : a₁ = a := h1
  obtain rfl : a₂ = a₁ := h2
  have hbb : b ≠ b' := fun h => hne (by rw [h])
  obtain ⟨T, hTp, hbT, haT⟩ := seam_tiling hβ hb
  obtain ⟨U, hUp, hbU, haU⟩ := seam_tiling hβ hb'
  have hTU : T ≠ U := by
    intro h
    subst h
    exact hbb (endsAt_unique (T := T) (y := 0) (by simpa [EndsAt] using hbT)
      (by simpa [EndsAt] using hbU))
  exact Psc.PeriodicPartnerTwinEndpoint.no_asymptotic_companion rightBranchLaws hβ
    branchExistence hg tw.ι tw.involutive.injective tw.commute.symm tw.right_asym
    tw.vertex_disjoint hTU (pairPeriodic_of_mem hTp hUp)
    ⟨0, periodic_ray_of_startsAt hβ hTp hUp haT haU⟩ ⟨b, by simpa [EndsAt] using hbT⟩

/-- **Theorem E(1).**  An injective first-letter map leaves at most one right vertex.  The
proof is the mirror of `theoremE_right` through `PeriodicPartnerReflection`. -/
theorem theoremE_left (hβ : 1 < S.β) (tw : Twin S) (hER : EventualRange S)
    (hg : Injective S.firstLetter) : (periodicLetters S.firstLetter).card ≤ 1 := by
  classical
  by_contra hR
  push Not at hR
  set E := eventualEdges S.lastLetter S.firstLetter (legalSeams S)
  have hcyc : (periodicLetters S.lastLetter).card + (periodicLetters S.firstLetter).card ≤
      E.card := hER.cycle
  obtain ⟨b, hb⟩ := Psc.PeriodicPartnerTwinEndpoint.exists_left_vertex_of_degree_two E
    (by rw [hER.right_vertices]; omega)
    (by rw [hER.left_vertices, hER.right_vertices]; omega)
  obtain ⟨⟨b₁, a⟩, he, ⟨b₂, a'⟩, he', h1, h2, hne⟩ := two_of_filter hb
  simp only at h1 h2
  obtain rfl : b₁ = b := h1
  obtain rfl : b₂ = b₁ := h2
  have haa : a ≠ a' := fun h => hne (by rw [h])
  obtain ⟨T, hTp, hbT, haT⟩ := seam_tiling hβ he
  obtain ⟨U, hUp, hbU, haU⟩ := seam_tiling hβ he'
  have hTU : T ≠ U := by
    intro h
    subst h
    exact haa (startsAt_unique (T := T) (y := 0) haT haU)
  -- reflected coordinates
  have laws := (leftBranchLaws (S := S)).toRightBranchLaws
  have hBranch : BranchExistence (reflectedAgreement AgreeLeft)
      (reflectedEndpoint (StartsAt (S := S))) := by
    intro V W hVW hA
    obtain ⟨y, c, d, h⟩ := leftBranchExistence hVW
      ((rightAsymptotic_reflection_iff AgreeLeft V W).mp hA)
    exact ⟨-y, c, d, (leftBranchAt_iff_reflected AgreeLeft StartsAt V W y c d).mp h⟩
  have hιasym : ∀ {V W : S.Hull}, RightAsymptotic (reflectedAgreement AgreeLeft) V W →
      RightAsymptotic (reflectedAgreement AgreeLeft) (tw.ι V) (tw.ι W) := by
    intro V W h
    exact (rightAsymptotic_reflection_iff AgreeLeft _ _).mpr
      (tw.left_asym ((rightAsymptotic_reflection_iff AgreeLeft V W).mp h))
  have start_end : ∀ V : S.Hull,
      VertexAtOrigin (reflectedEndpoint (StartsAt (S := S))) V ↔ VertexAtOrigin EndsAt V := by
    intro V
    constructor
    · rintro ⟨c, hc⟩
      have hc : StartsAt V 0 c := by simpa [reflectedEndpoint] using hc
      exact endsAt_of_startsAt_finite hc
    · rintro ⟨c, hc⟩
      obtain ⟨d, hd⟩ := startsAt_of_endsAt hc
      exact ⟨d, by simpa [reflectedEndpoint] using hd⟩
  have hdisjoint : ∀ V : S.Hull, VertexAtOrigin (reflectedEndpoint (StartsAt (S := S))) V →
      ¬ VertexAtOrigin (reflectedEndpoint (StartsAt (S := S))) (tw.ι V) := by
    intro V hV hιV
    exact tw.vertex_disjoint V ((start_end V).mp hV) ((start_end _).mp hιV)
  exact Psc.PeriodicPartnerTwinEndpoint.no_asymptotic_companion laws hβ hBranch hg tw.ι
    tw.involutive.injective tw.commute.symm hιasym hdisjoint hTU (pairPeriodic_of_mem hTp hUp)
    ((rightAsymptotic_reflection_iff AgreeLeft T U).mpr
      ⟨0, left_periodic_ray hβ hTp hUp hbT hbU⟩)
    ((start_end T).mpr ⟨_, by simpa [EndsAt] using hbT⟩)

/-! ## Theorem R, items 1–3 -/

/-- **Theorem R (items 1–3) on the hull.**  Under the twin and eventual-range inputs: both
endpoint maps are non-injective with exactly two periodic letters, all four seams are legal,
every positive power has even trace, the determinant is even, and the characteristic
polynomial reduces to `X³` or `X(X+1)²` modulo two. -/
theorem theoremR (hβ : 1 < S.β) (tw : Twin S) (hER : EventualRange S) :
    ¬ Injective S.lastLetter ∧ ¬ Injective S.firstLetter ∧
      (periodicLetters S.lastLetter).card = 2 ∧ (periodicLetters S.firstLetter).card = 2 ∧
      (periodicLetters S.lastLetter ×ˢ periodicLetters S.firstLetter) ⊆ legalSeams S ∧
      let M := S.incidence.map (Nat.castRingHom ℤ)
      (∀ n : ℕ, 0 < n → Even ((S.incidence ^ n).trace)) ∧ Even M.det ∧
        (M.charpoly.map (Int.castRingHom F₂) = Polynomial.X ^ 3 ∨
          M.charpoly.map (Int.castRingHom F₂) = Polynomial.X * (Polynomial.X + 1) ^ 2) := by
  obtain ⟨hl, hf, hcl, hcf, hcomplete⟩ := complete_range_of_edge_bound S.lastLetter
    S.firstLetter (legalSeams S) (theoremE_right hβ tw hER) (theoremE_left hβ tw hER)
    hER.cycle
  exact ⟨hl, hf, hcl, hcf, hcomplete, hull_parity S hβ hcl hcf hcomplete tw.ι tw.commute
    tw.involutive tw.free⟩

end Psc.PeriodicPartnerHull
