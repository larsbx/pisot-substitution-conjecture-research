/- Archived geometry candidate, not kernel checked. All source geometry comes from the
   existing hull and named Twin contract; no H4 or concrete twin-existence assertion. -/
import PaddedRectangleDraft
import PscVerif.PeriodicPartnerHullTheoremR

namespace Psc.PeriodicPartnerHull.HullSeamCycleDraft
open Function Set LengthSubst Psc.PeriodicPartnerDynamics Psc.PeriodicPartnerReflection
open Psc.PeriodicPartnerSelection Psc.PeriodicPartnerFixedPointHull
open Psc.PeriodicPartnerFixedPointParity Psc.PeriodicPartnerFixedPointClassification
open Psc.PeriodicPartnerEvenTails Psc.PaddedRectangleDraft
variable {S : LengthSubst (Fin 3)}

/-- A common period is a product of the four actual periods, not a base-period assumption. -/
theorem common_period_four (U : Fin 2 → Fin 2 → S.Hull)
    (hp : ∀ i j, U i j ∈ periodicPts (inflateH (S := S))) :
    ∃ n > 0, ∀ i j, inflateH^[n] (U i j) = U i j := by
  obtain ⟨a, ha, ha'⟩ := hp 0 0
  obtain ⟨b, hb, hb'⟩ := hp 0 1
  obtain ⟨c, hc, hc'⟩ := hp 1 0
  obtain ⟨d, hd, hd'⟩ := hp 1 1
  refine ⟨a*b*c*d, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hc) hd, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [Nat.mul_assoc] using (ha'.mul_const (b*c*d)).eq
  · simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using (hb'.mul_const (a*c*d)).eq
  · simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using (hc'.mul_const (a*b*d)).eq
  · simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using (hd'.mul_const (a*b*c)).eq

/-- A left branch on periodic points with no origin vertex lies strictly to the left. -/
theorem left_branch_negative (hβ : 1 < S.β) {T U : S.Hull}
    (hp : PairPeriodic (inflateH (S := S)) T U)
    (h0 : ¬ VertexAtOrigin EndsAt T) {x : ℝ} {a b : Fin 3}
    (h : LeftBranchAt AgreeLeft StartsAt T U x a b) : x < 0 := by
  have hr := (leftBranchAt_iff_reflected AgreeLeft StartsAt T U x a b).mp h
  have hx := branch_nonneg_of_pairPeriodic (leftBranchLaws (S := S)).toRightBranchLaws hβ hp hr
  have hne : x ≠ 0 := by
    intro he; subst x
    exact h0 (endsAt_of_startsAt_finite h.2.1)
  have hx' : 0 ≤ -x := hx
  exact lt_of_le_of_ne (by linarith) hne

/-- The right branch of a periodic pair without an origin vertex lies strictly to the right. -/
theorem right_branch_positive (hβ : 1 < S.β) {T U : S.Hull}
    (hp : PairPeriodic (inflateH (S := S)) T U)
    (h0 : ¬ VertexAtOrigin EndsAt T) {x : ℝ} {a b : Fin 3}
    (h : BranchAt AgreeRight EndsAt T U x a b) : 0 < x := by
  have hx := branch_nonneg_of_pairPeriodic (rightBranchLaws (S := S)) hβ hp h
  refine lt_of_le_of_ne hx ?_
  intro e
  apply h0
  exact ⟨a, by simpa only [← e] using h.2.1⟩

/-- Positive central interval: first/last letters are the actual boundary tile labels. -/
theorem central_word (T : S.Hull) {l r : ℝ} (hlr : l < r) {a b : Fin 3}
    (ha : StartsAt T l a) (hb : EndsAt T r b) :
    ∃ w : List (Fin 3), (∀ q ∈ S.place w l, q ∈ T.1) ∧
      l + (w.map S.ℓ).sum = r ∧ w.head? = some a ∧ w.getLast? = some b := by
  obtain ⟨c,hc⟩ := startsAt_of_endsAt hb
  obtain ⟨w,hw,hs⟩ := exists_word T.2.1 hlr.le ⟨a,ha⟩ ⟨c,hc⟩
  have hn : w ≠ [] := by intro e; subst w; simp at hs; linarith
  have hh : w.head? = some a := by
    obtain ⟨d,tail,rfl⟩ := List.exists_cons_of_ne_nil hn
    have hd : StartsAt T l d := hw _ (by simp [LengthSubst.place])
    simp [startsAt_unique hd ha]
  have ht : EndsAt T r (w.getLast hn) := by
    have he := hw _ (S.place_last hn l)
    change (w.getLast hn, r - S.ℓ (w.getLast hn)) ∈ T.1
    simpa only [hs] using he
  exact ⟨w,hw,hs,hh,by rw [List.getLast?_eq_some_getLast hn, endsAt_unique ht hb]⟩

/-- Extract the four placed central words and row/column pads from actual fixed tilings.
    Row and column boundary labels are indexed separately. -/
theorem extract_padded_words (U : Fin 2 → Fin 2 → S.Hull) (n : ℕ) (hn : 0 < n)
    (hβ : 1 < S.β) (hf : ∀ i j, inflateH^[n] (U i j) = U i j)
    (l r : Fin 2 → ℝ) (hl : ∀ i, l i < 0) (hr : ∀ j, 0 < r j)
    (A B : Fin 2 → Fin 2 → Fin 3)
    (ha : ∀ i j, StartsAt (U i j) (l i) (A i j))
    (hb : ∀ i j, EndsAt (U i j) (r j) (B i j))
    (hleft : ∀ i, AgreeLeft (U i 0) (U i 1) (l i))
    (hright : ∀ j, AgreeRight (U 0 j) (U 1 j) (r j)) :
    ∃ (w : Fin 2 → Fin 2 → List (Fin 3)) (L R : Fin 2 → List (Fin 3)),
      (∀ i j, (w i j).head? = some (A i j)) ∧
      (∀ i j, (w i j).getLast? = some (B i j)) ∧
      (∀ i j, (w i j).flatMap (S.iterWord n) = L i ++ w i j ++ R j) := by
  classical
  choose w hw hsum hhead hlast using fun i j => central_word (U i j)
    ((hl i).trans (hr j)) (ha i j) (hb i j)
  have hpow : ∀ i j, (S.pow n).inflate (U i j).1 = (U i j).1 := by
    intro i j; rw [inflate_pow, ← hull_iterate_val, hf i j]
  have hβn : 1 ≤ (S.pow n).β := (one_lt_pow₀ hβ hn.ne').le
  have hrv : ∀ i j, ∃ c, (c,r j) ∈ (U i j).1 := fun i j => startsAt_of_endsAt (hb i j)
  have raw : ∀ i j, ∃ p q : List (Fin 3),
      (∀ t ∈ (S.pow n).place p ((S.pow n).β * l i), t ∈ (U i j).1) ∧
      (S.pow n).β * l i + (p.map (S.pow n).ℓ).sum = l i ∧
      (∀ t ∈ (S.pow n).place q (r j), t ∈ (U i j).1) ∧
      r j + (q.map (S.pow n).ℓ).sum = (S.pow n).β * r j ∧
      (w i j).flatMap (S.pow n).σ = p ++ w i j ++ q := by
    intro i j
    exact inflate_word (L := S.pow n) (U i j).2.1 (hpow i j) hβn
      (hl i).le (hr j).le (by simpa only [place_pow] using hw i j)
      (hsum i j) ⟨A i j, ha i j⟩ (hrv i j)
  choose p q hp hps hq hqs he using raw
  have hpeq : ∀ i j, p i j = p i 0 := by
    intro i j; fin_cases j
    · rfl
    · exact (left_pads (L := S.pow n) (U i 1).2.1 (hleft i)
        (hp i 0) (hp i 1) (hps i 0) (hps i 1)).symm
  have hqeq : ∀ i j, q i j = q 0 j := by
    intro i j; fin_cases i
    · rfl
    · exact (right_pads (L := S.pow n) (U 1 j).2.1 (hright j)
        (hq 0 j) (hq 1 j) (hqs 0 j) (hqs 1 j)).symm
  refine ⟨w,fun i => p i 0,fun j => q 0 j,hhead,hlast,?_⟩
  intro i j
  change (w i j).flatMap (S.pow n).σ = _
  rw [he i j, hpeq i j, hqeq i j]

/-- Actual periodic four-tiling rectangle, with no origin vertices, is impossible under
    the nonunit spectral hypotheses. There is no abstract RectangleOrigin premise. -/
theorem no_interior_rectangle (hβ : 1 < S.β)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hdet : 1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖)
    (U : Fin 2 → Fin 2 → S.Hull)
    (hp : ∀ i j, U i j ∈ periodicPts (inflateH (S := S)))
    (h0 : ∀ i j, ¬ VertexAtOrigin EndsAt (U i j))
    (hl : ∀ i, LeftAsymptotic AgreeLeft (U i 0) (U i 1))
    (hr : ∀ j, RightAsymptotic AgreeRight (U 0 j) (U 1 j))
    (hdl : ∀ i, U i 0 ≠ U i 1) (hdr : ∀ j, U 0 j ≠ U 1 j) : False := by
  classical
  obtain ⟨n,hn,hf⟩ := common_period_four U hp
  choose l a b hleft using fun i => leftBranchExistence (hdl i) (hl i)
  choose r c d hright using fun j => branchExistence (hdr j) (hr j)
  have hlneg : ∀ i, l i < 0 := fun i => left_branch_negative hβ
    (pairPeriodic_of_mem (hp i 0) (hp i 1)) (h0 i 0) (hleft i)
  have hrpos : ∀ j, 0 < r j := fun j => right_branch_positive hβ
    (pairPeriodic_of_mem (hp 0 j) (hp 1 j)) (h0 0 j) (hright j)
  let A : Fin 2 → Fin 2 → Fin 3 := fun i j => if j = 0 then a i else b i
  let B : Fin 2 → Fin 2 → Fin 3 := fun i j => if i = 0 then c j else d j
  have ha : ∀ i j, StartsAt (U i j) (l i) (A i j) := by
    intro i j; fin_cases j
    · simpa [A] using (hleft i).2.1
    · simpa [A] using (hleft i).2.2.1
  have hb : ∀ i j, EndsAt (U i j) (r j) (B i j) := by
    intro i j; fin_cases i
    · simpa [B] using (hright j).2.1
    · simpa [B] using (hright j).2.2.1
  obtain ⟨w,L,R,hh,ht,he⟩ := extract_padded_words U n hn hβ hf l r hlneg hrpos A B ha hb
    (fun i => (hleft i).1) (fun j => (hright j).1)
  apply no_branched_padded_rectangle_hull S hM hdet hn L R he
  constructor
  · intro i h
    rw [hh i 0, hh i 1] at h
    exact (hleft i).2.2.2 (by simpa [A] using h)
  · intro j h
    rw [ht 0 j, ht 1 j] at h
    exact (hright j).2.2.2 (by simpa [B] using h)

/-- Compose with the four actual seam twins. Twin itself remains a named hypothesis. -/
theorem no_complete_nonunit_twin_square (hβ : 1 < S.β) (tw : Twin S)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hdet : 1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖)
    (a b : Fin 2 → Fin 3) (ha : a 0 ≠ a 1) (hb : b 0 ≠ b 1)
    (he : ∀ i j, (b i,a j) ∈ eventualEdges S.lastLetter S.firstLetter (legalSeams S)) : False := by
  classical
  choose T hp hl hr using fun i j => seam_tiling hβ (he i j)
  let U : Fin 2 → Fin 2 → S.Hull := fun i j => tw.ι (T i j)
  have hperiod : ∀ i j, U i j ∈ periodicPts (inflateH (S := S)) := by
    intro i j
    obtain ⟨n,hn,hfix⟩ := hp i j
    refine ⟨n,hn,?_⟩
    change inflateH^[n] (tw.ι (T i j)) = tw.ι (T i j)
    rw [(tw.commute.iterate_left n) (T i j), hfix]
  have h0 : ∀ i j, ¬ VertexAtOrigin EndsAt (U i j) := fun i j =>
    tw.vertex_disjoint (T i j) ⟨b i, by simpa [EndsAt] using hl i j⟩
  have hleft : ∀ i, LeftAsymptotic AgreeLeft (U i 0) (U i 1) := fun i =>
    tw.left_asym ⟨0,left_periodic_ray hβ (hp i 0) (hp i 1) (hl i 0) (hl i 1)⟩
  have hright : ∀ j, RightAsymptotic AgreeRight (U 0 j) (U 1 j) := fun j =>
    tw.right_asym ⟨0,periodic_ray_of_startsAt hβ (hp 0 j) (hp 1 j) (hr 0 j) (hr 1 j)⟩
  have hdl : ∀ i, U i 0 ≠ U i 1 := by
    intro i h
    have ht : T i 0 = T i 1 := tw.involutive.injective h
    exact ha (startsAt_unique (T := T i 0) (y := 0) (hr i 0) (ht.symm ▸ hr i 1))
  have hdr : ∀ j, U 0 j ≠ U 1 j := by
    intro j h
    have ht : T 0 j = T 1 j := tw.involutive.injective h
    have h1 : EndsAt (T 0 j) 0 (b 0) := by simpa [EndsAt] using hl 0 j
    have h2 : EndsAt (T 1 j) 0 (b 1) := by simpa [EndsAt] using hl 1 j
    exact hb (endsAt_unique h1 (ht.symm ▸ h2))
  exact no_interior_rectangle hβ hM hdet U hperiod h0 hleft hright hdl hdr

/-- Uses Theorem R's complete square, not its cohomological conclusion. -/
theorem no_nonunit_residue_named_contracts (hβ : 1 < S.β) (tw : Twin S) (er : EventualRange S)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hdet : 1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖) : False := by
  classical
  obtain ⟨_,_,hbc,hac,hcomplete,_⟩ := theoremR hβ tw er
  obtain ⟨b0,hb0,b1,hb1,hb⟩ := Finset.one_lt_card.mp (show 1 < (periodicLetters S.lastLetter).card by omega)
  obtain ⟨a0,ha0,a1,ha1,ha⟩ := Finset.one_lt_card.mp (show 1 < (periodicLetters S.firstLetter).card by omega)
  let a : Fin 2 → Fin 3 := ![a0,a1]
  let b : Fin 2 → Fin 3 := ![b0,b1]
  apply no_complete_nonunit_twin_square hβ tw hM hdet a b
    (by simpa [a] using ha) (by simpa [b] using hb)
  intro i j
  have hi : b i ∈ periodicLetters S.lastLetter := by
    fin_cases i
    · simpa [b] using hb0
    · simpa [b] using hb1
  have hj : a j ∈ periodicLetters S.firstLetter := by
    fin_cases j
    · simpa [a] using ha0
    · simpa [a] using ha1
  exact Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hcomplete (Finset.mem_product.mpr ⟨hi,hj⟩)⟩

end Psc.PeriodicPartnerHull.HullSeamCycleDraft
