/-
Candidate only, outside the governed proof bank.
Extract one genuinely placed rectangle at a common inflation power and
turn a literal factorization into its common geometric separator.
No incidence hypothesis enters this module.
-/
import RectangleCandidate

set_option autoImplicit false

namespace Psc.RectangleGeometryBridgeDraft
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerEvenTails
open Psc.PeriodicPartnerHull.RectangleGeometryDraft

/-- Four periodic points have a common strictly positive period. No choice of
translation or assumption that their individual periods are equal is needed. -/
theorem common_period_four {X : Type*} (f : X → X) (T : Fin 2 → Fin 2 → X)
    (hp : ∀ i j, T i j ∈ periodicPts f) :
    ∃ n > 0, ∀ i j, f^[n] (T i j) = T i j := by
  obtain ⟨a, ha, h00⟩ := hp 0 0
  obtain ⟨b, hb, h01⟩ := hp 0 1
  obtain ⟨c, hc, h10⟩ := hp 1 0
  obtain ⟨d, hd, h11⟩ := hp 1 1
  refine ⟨a * b * c * d, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hc) hd, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact (((h00.mul_const b).mul_const c).mul_const d).eq
  · exact (((h01.const_mul a).mul_const c).mul_const d).eq
  · exact ((h10.const_mul (a * b)).mul_const d).eq
  · exact (h11.const_mul (a * b * c)).eq

section Geometry
variable {α : Type*} {L : LengthSubst α}

/-- The common left ray supplies an actual shared vertex strictly left of
zero. Select the start of the tile covering a point below both thresholds. -/
theorem shared_left_vertex {T U : Set (α × ℝ)} (hT : L.IsTiling T)
    (h : ∃ y, L.AgreeOn (Iio y) T U) :
    ∃ a < 0, (∃ c, (c, a) ∈ T) ∧ (∃ c, (c, a) ∈ U) ∧ L.AgreeOn (Iio a) T U := by
  obtain ⟨y, hy⟩ := h
  let x : ℝ := min y 0 - 1
  have hxy : x < y := by dsimp [x]; linarith [min_le_left y (0 : ℝ)]
  have hx0 : x < 0 := by dsimp [x]; linarith [min_le_right y (0 : ℝ)]
  obtain ⟨p, ⟨hp, hx⟩, -⟩ := hT x
  have hpU := (hy p ⟨x, hx, hxy⟩).mp hp
  have hstart : p.2 ≤ x := hx.1
  exact ⟨p.2, lt_of_le_of_lt hstart hx0, ⟨p.1, hp⟩, ⟨p.1, hpU⟩,
    hy.mono (fun _ hz => lt_trans hz (lt_of_le_of_lt hstart hxy))⟩

/-- The common right ray supplies an actual shared vertex strictly right of
zero. Use the far end of a shared tile, not its possibly too-early start. -/
theorem shared_right_vertex {T U : Set (α × ℝ)} (hT : L.IsTiling T) (hU : L.IsTiling U)
    (h : ∃ y, L.AgreeOn (Ioi y) T U) :
    ∃ b > 0, (∃ c, (c, b) ∈ T) ∧ (∃ c, (c, b) ∈ U) ∧ L.AgreeOn (Ioi b) T U := by
  obtain ⟨y, hy⟩ := h
  let x : ℝ := max y 0 + 1
  have hyx : y < x := by dsimp [x]; linarith [le_max_left y (0 : ℝ)]
  have h0x : 0 < x := by dsimp [x]; linarith [le_max_right y (0 : ℝ)]
  obtain ⟨p, ⟨hp, hx⟩, -⟩ := hT x
  have hpU := (hy p ⟨x, hx, hyx⟩).mp hp
  have hend : x < p.2 + L.ℓ p.1 := hx.2
  exact ⟨p.2 + L.ℓ p.1, lt_trans h0x hend, start_after hT hp, start_after hU hpU,
    hy.mono (fun _ hz => lt_trans (lt_trans hyx hend) hz)⟩

/-- A complete extraction packet: each endpoint is a vertex of the actual
tilings, all three placed words have their literal spans, and padding is
labelwise equality (not merely equality between lengths or counts). -/
structure PaddedWords (L : LengthSubst α) (T : Fin 2 → Fin 2 → Set (α × ℝ)) where
  a : Fin 2 → ℝ
  b : Fin 2 → ℝ
  u : Fin 2 → Fin 2 → List α
  l : Fin 2 → List α
  r : Fin 2 → List α
  left_negative : ∀ i, a i < 0
  right_positive : ∀ j, 0 < b j
  left_vertex : ∀ i j, ∃ c, (c, a i) ∈ T i j
  right_vertex : ∀ i j, ∃ c, (c, b j) ∈ T i j
  left_agree : ∀ i, L.AgreeOn (Iio (a i)) (T i 0) (T i 1)
  right_agree : ∀ j, L.AgreeOn (Ioi (b j)) (T 0 j) (T 1 j)
  placed : ∀ i j, ∀ t ∈ L.place (u i j) (a i), t ∈ T i j
  length_eq : ∀ i j, a i + ((u i j).map L.ℓ).sum = b j
  left_pad_placed : ∀ i j, ∀ t ∈ L.place (l i) (L.β * a i), t ∈ T i j
  left_pad_length : ∀ i, L.β * a i + ((l i).map L.ℓ).sum = a i
  right_pad_placed : ∀ i j, ∀ t ∈ L.place (r j) (b j), t ∈ T i j
  right_pad_length : ∀ j, b j + ((r j).map L.ℓ).sum = L.β * b j
  padding : ∀ i j, (u i j).flatMap L.σ = l i ++ u i j ++ r j

/-- Fixed tilings with exact paired tails admit a padded word rectangle.
The common left pads come from `left_pads`, the common right pads from
`right_pads`, so they are tied to their actual row and column. -/
theorem extract_padded_words [Finite α] (T : Fin 2 → Fin 2 → Set (α × ℝ))
    (hT : ∀ i j, L.IsTiling (T i j)) (hf : ∀ i j, L.inflate (T i j) = T i j)
    (hβ : 1 ≤ L.β)
    (hl : ∀ i, ∃ y, L.AgreeOn (Iio y) (T i 0) (T i 1))
    (hr : ∀ j, ∃ y, L.AgreeOn (Ioi y) (T 0 j) (T 1 j)) :
    Nonempty (PaddedWords L T) := by
  classical
  choose a ha ha0 ha1 hleft using fun i => shared_left_vertex (hT i 0) (hl i)
  choose b hb hb0 hb1 hright using fun j => shared_right_vertex (hT 0 j) (hT 1 j) (hr j)
  have hav : ∀ i j, ∃ c, (c, a i) ∈ T i j := by
    intro i j
    fin_cases j
    · exact ha0 i
    · exact ha1 i
  have hbv : ∀ i j, ∃ c, (c, b j) ∈ T i j := by
    intro i j
    fin_cases i
    · exact hb0 j
    · exact hb1 j
  choose u hu hlen using fun i j => exists_word (hT i j)
    (le_of_lt (lt_trans (ha i) (hb j))) (hav i j) (hbv i j)
  choose l r hpl hll hpr hrr hpad using fun i j => inflate_word (hT i j) (hf i j) hβ
    (ha i).le (hb j).le (hu i j) (hlen i j) (hav i j) (hbv i j)
  have leq : ∀ i j, l i j = l i 0 := by
    intro i j
    fin_cases j
    · rfl
    · exact (left_pads (hT i 1) (hleft i) (hpl i 0) (hpl i 1) (hll i 0) (hll i 1)).symm
  have req : ∀ i j, r i j = r 0 j := by
    intro i j
    fin_cases i
    · rfl
    · exact (right_pads (hT 1 j) (hright j) (hpr 0 j) (hpr 1 j) (hrr 0 j) (hrr 1 j)).symm
  refine ⟨{
    a := a
    b := b
    u := u
    l := fun i => l i 0
    r := fun j => r 0 j
    left_negative := ha
    right_positive := hb
    left_vertex := hav
    right_vertex := hbv
    left_agree := hleft
    right_agree := hright
    placed := hu
    length_eq := hlen
    left_pad_placed := ?_
    left_pad_length := fun i => hll i 0
    right_pad_placed := ?_
    right_pad_length := fun j => hrr 0 j
    padding := ?_ }⟩
  · intro i j t ht
    rw [← leq i j] at ht
    exact hpl i j t ht
  · intro i j t ht
    rw [← req i j] at ht
    exact hpr i j t ht
  · intro i j
    rw [← leq i j, ← req i j]
    exact hpad i j

/-- A common placed word gives agreement on every tile meeting its half-open
span, also when the witness is not at the tile's starting coordinate. -/
theorem agree_on_placed_span {T U : Set (α × ℝ)} (hT : L.IsTiling T) (hU : L.IsTiling U)
    {w : List α} {a : ℝ} (ht : ∀ q ∈ L.place w a, q ∈ T)
    (hu : ∀ q ∈ L.place w a, q ∈ U) :
    L.AgreeOn (Ico a (a + (w.map L.ℓ).sum)) T U := by
  intro p ⟨x, hpx, hx⟩
  obtain ⟨q, hq, hxq⟩ := L.place_cover hx
  exact ⟨fun hp => ((hT x).unique ⟨hp, hpx⟩ ⟨ht q hq, hxq⟩) ▸ hu q hq,
    fun hp => ((hU x).unique ⟨hp, hpx⟩ ⟨hu q hq, hxq⟩) ▸ ht q hq⟩

theorem extend_left {T U : Set (α × ℝ)} (hT : L.IsTiling T) (hU : L.IsTiling U)
    {a z : ℝ} {w : List α} (ha : L.AgreeOn (Iio a) T U)
    (ht : ∀ q ∈ L.place w a, q ∈ T) (hu : ∀ q ∈ L.place w a, q ∈ U)
    (hw : a + (w.map L.ℓ).sum = z) : L.AgreeOn (Iio z) T U := by
  have hs := agree_on_placed_span hT hU ht hu
  rw [hw] at hs
  intro p ⟨x, hpx, hx⟩
  by_cases hxa : x < a
  · exact ha p ⟨x, hpx, hxa⟩
  · exact hs p ⟨x, hpx, le_of_not_gt hxa, hx⟩

/-- The right extension treats a witness at the outer endpoint as part of
the right ray: positive tile support, not endpoint equality, is decisive. -/
theorem extend_right {T U : Set (α × ℝ)} (hT : L.IsTiling T) (hU : L.IsTiling U)
    {z b : ℝ} {w : List α} (hb : L.AgreeOn (Ioi b) T U)
    (ht : ∀ q ∈ L.place w z, q ∈ T) (hu : ∀ q ∈ L.place w z, q ∈ U)
    (hw : z + (w.map L.ℓ).sum = b) : L.AgreeOn (Ioi z) T U := by
  have hs := agree_on_placed_span hT hU ht hu
  rw [hw] at hs
  intro p ⟨x, hpx, hx⟩
  by_cases hxb : x < b
  · exact hs p ⟨x, hpx, hx.le, hxb⟩
  · exact hb p (L.supp_inter_Ioi (lt_of_le_of_lt (le_of_not_gt hxb) hpx.2))

/-- A separator is a vertex in each cell together with the complete paired
left and right agreements at that very coordinate. -/
structure SharedSeparator (L : LengthSubst α) (T : Fin 2 → Fin 2 → Set (α × ℝ))
    (z : ℝ) : Prop where
  vertex : ∀ i j, ∃ c, (c, z) ∈ T i j
  left : ∀ i, L.AgreeOn (Iio z) (T i 0) (T i 1)
  right : ∀ j, L.AgreeOn (Ioi z) (T 0 j) (T 1 j)

/-- Literal factorization yields one actual cut, including either empty
factor. Each prefix and suffix comes from the extracted placed word. -/
theorem factor_cut {T : Fin 2 → Fin 2 → Set (α × ℝ)} (hT : ∀ i j, L.IsTiling (T i j))
    (R : PaddedWords L T) {p q : Fin 2 → List α}
    (hfactor : ∀ i j, R.u i j = p i ++ q j) :
    ∃ z, (∀ i, R.a i + ((p i).map L.ℓ).sum = z) ∧
      (∀ j, R.b j - ((q j).map L.ℓ).sum = z) ∧ SharedSeparator L T z := by
  have hlen : ∀ i j, R.a i + ((p i).map L.ℓ).sum + ((q j).map L.ℓ).sum = R.b j := by
    intro i j
    have h := R.length_eq i j
    rw [hfactor i j, List.map_append, List.sum_append] at h
    linarith
  obtain ⟨z, hzL, hzR⟩ := Psc.MatrixRectangleDraft.rectangle_cut R.a R.b
    (fun i => ((p i).map L.ℓ).sum) (fun j => ((q j).map L.ℓ).sum) hlen
  have hp : ∀ i j, ∀ t ∈ L.place (p i) (R.a i), t ∈ T i j := by
    intro i j t ht
    have h := R.placed i j
    rw [hfactor i j, Psc.PeriodicPartnerEvenTails.place_append] at h
    exact h t (List.mem_append.mpr (Or.inl ht))
  have hq : ∀ i j, ∀ t ∈ L.place (q j) z, t ∈ T i j := by
    intro i j t ht
    have h := R.placed i j
    rw [hfactor i j, Psc.PeriodicPartnerEvenTails.place_append, hzL i] at h
    exact h t (List.mem_append.mpr (Or.inr ht))
  refine ⟨z, hzL, hzR, ⟨?_, ?_, ?_⟩⟩
  · intro i j
    cases hqj : q j with
    | nil =>
      have h := hzR j
      simp only [hqj, List.map_nil, List.sum_nil, sub_zero] at h
      rw [← h]
      exact R.right_vertex i j
    | cons c w =>
      exact ⟨c, hq i j (c, z) (by simp [hqj, LengthSubst.place])⟩
  · intro i
    exact extend_left (hT i 0) (hT i 1) (R.left_agree i) (hp i 0) (hp i 1) (hzL i)
  · intro j
    exact extend_right (hT 0 j) (hT 1 j) (R.right_agree j) (hq 0 j) (hq 1 j)
      (by linarith [hzR j])

/-- Any separator of a fixed expanding rectangle having the two required
distinctness witnesses must be at zero, independently of its extraction. -/
theorem shared_separator_zero [Nonempty α] {T : Fin 2 → Fin 2 → Set (α × ℝ)}
    (hf : ∀ i j, L.inflate (T i j) = T i j) (hβ : 1 < L.β)
    (hdl : T 0 0 ≠ T 0 1) (hdr : T 0 0 ≠ T 1 0) {z : ℝ}
    (h : SharedSeparator L T z) : z = 0 :=
  separator_zero T hf hβ (h.left 0) (h.right 0) hdl hdr

/-- The common cut of every literal factor witness is zero. -/
theorem factor_cut_zero [Nonempty α] {T : Fin 2 → Fin 2 → Set (α × ℝ)}
    (hT : ∀ i j, L.IsTiling (T i j)) (hf : ∀ i j, L.inflate (T i j) = T i j)
    (hβ : 1 < L.β) (hdl : T 0 0 ≠ T 0 1) (hdr : T 0 0 ≠ T 1 0)
    (R : PaddedWords L T) {p q : Fin 2 → List α}
    (hfactor : ∀ i j, R.u i j = p i ++ q j) :
    (∀ i, R.a i + ((p i).map L.ℓ).sum = 0) ∧
      (∀ j, R.b j - ((q j).map L.ℓ).sum = 0) ∧ SharedSeparator L T 0 := by
  obtain ⟨z, hp, hq, hsep⟩ := factor_cut hT R hfactor
  have hz := shared_separator_zero hf hβ hdl hdr hsep
  subst z
  exact ⟨hp, hq, hsep⟩

/-- Inflation periodicity on the original hull is fixedness of one powered
length substitution on the actual tile sets. -/
theorem common_hull_power [Nonempty α] (U : Fin 2 → Fin 2 → L.Hull)
    (hp : ∀ i j, U i j ∈ periodicPts (inflateH (S := L))) :
    ∃ n > 0, ∀ i j, (L.pow n).inflate (U i j).1 = (U i j).1 := by
  obtain ⟨n, hn, hfix⟩ := common_period_four (inflateH (S := L)) U hp
  exact ⟨n, hn, fun i j => by rw [inflate_pow, ← hull_iterate_val, hfix i j]⟩

/-- The actual hull extraction, with the same coordinates and lengths
at a common positive power. No algebraic hypothesis here. -/
theorem extract_hull_rectangle [Finite α] [Nonempty α] (hβ : 1 < L.β)
    (U : Fin 2 → Fin 2 → L.Hull)
    (hp : ∀ i j, U i j ∈ periodicPts (inflateH (S := L)))
    (hl : ∀ i, Psc.PeriodicPartnerReflection.LeftAsymptotic AgreeLeft (U i 0) (U i 1))
    (hr : ∀ j, Psc.PeriodicPartnerDynamics.RightAsymptotic AgreeRight (U 0 j) (U 1 j)) :
    ∃ n > 0, (∀ i j, (L.pow n).inflate (U i j).1 = (U i j).1) ∧
      Nonempty (PaddedWords (L.pow n) (fun i j => (U i j).1)) := by
  obtain ⟨n, hn, hfix⟩ := common_hull_power U hp
  have hβn : 1 < (L.pow n).β := one_lt_pow₀ hβ (Nat.ne_of_gt hn)
  have htil : ∀ i j, (L.pow n).IsTiling (U i j).1 := fun i j => (U i j).2.1
  have hleft : ∀ i, ∃ y, (L.pow n).AgreeOn (Iio y) (U i 0).1 (U i 1).1 := by
    intro i
    obtain ⟨y, hy⟩ := hl i
    exact ⟨y, hy⟩
  have hright : ∀ j, ∃ y, (L.pow n).AgreeOn (Ioi y) (U 0 j).1 (U 1 j).1 := by
    intro j
    obtain ⟨y, hy⟩ := hr j
    exact ⟨y, hy⟩
  exact ⟨n, hn, hfix, extract_padded_words (fun i j => (U i j).1) htil hfix hβn.le hleft hright⟩

/-- The exact algebra-to-geometry interface. State it on the original
substitution and a positive power, not on a new incidence. This is proved
for the irreducible nonunit ternary case by the separate #689 binding. -/
def LiteralPaddingFactorization (L : LengthSubst α) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (u : Fin 2 → Fin 2 → List α) (l r : Fin 2 → List α),
    (∀ i j, (u i j).flatMap (L.iterWord n) = l i ++ u i j ++ r j) →
    ∃ p q : Fin 2 → List α, ∀ i j, u i j = p i ++ q j

/-- All geometry-to-origin work, independently checkable with the exact
literal-factorization proposition as its only algebraic input. -/
theorem origin_cut_of_factorization [Finite α] [Nonempty α] (hβ : 1 < L.β)
    (hfac : LiteralPaddingFactorization L) (U : Fin 2 → Fin 2 → L.Hull)
    (hp : ∀ i j, U i j ∈ periodicPts (inflateH (S := L)))
    (hl : ∀ i, Psc.PeriodicPartnerReflection.LeftAsymptotic AgreeLeft (U i 0) (U i 1))
    (hr : ∀ j, Psc.PeriodicPartnerDynamics.RightAsymptotic AgreeRight (U 0 j) (U 1 j))
    (hdl : U 0 0 ≠ U 0 1) (hdr : U 0 0 ≠ U 1 0) :
    SharedSeparator L (fun i j => (U i j).1) 0 ∧
      ∀ z, SharedSeparator L (fun i j => (U i j).1) z → z = 0 := by
  obtain ⟨n, hn, hfix, ⟨R⟩⟩ := extract_hull_rectangle hβ U hp hl hr
  obtain ⟨p, q, hfactor⟩ := hfac n hn R.u R.l R.r R.padding
  have hβn : 1 < (L.pow n).β := one_lt_pow₀ hβ (Nat.ne_of_gt hn)
  have htil : ∀ i j, (L.pow n).IsTiling (U i j).1 := fun i j => (U i j).2.1
  have hdl' : (U 0 0).1 ≠ (U 0 1).1 := fun h => hdl (Subtype.ext h)
  have hdr' : (U 0 0).1 ≠ (U 1 0).1 := fun h => hdr (Subtype.ext h)
  obtain ⟨-, -, hcut⟩ := factor_cut_zero htil hfix hβn hdl' hdr' R hfactor
  refine ⟨⟨hcut.vertex, hcut.left, hcut.right⟩, fun z hz => ?_⟩
  exact shared_separator_zero hfix hβn hdl' hdr' ⟨hz.vertex, hz.left, hz.right⟩

end Geometry

section Ternary
open Psc.PeriodicPartnerSelection
open Psc.PeriodicPartnerFixedPointHull Psc.PeriodicPartnerFixedPointParity
open Psc.PeriodicPartnerFixedPointClassification
open Psc.PeriodicPartnerHull.TwinRectangleEndpointDraft
variable {S : LengthSubst (Fin 3)}

/-- Discharge the geometric #675 contract from the literal algebraic one.
The starts-at vertex is converted to ends-at, without changing tiling. -/
theorem rectangleOrigin_of_factorization (hβ : 1 < S.β)
    (hfac : LiteralPaddingFactorization S) : RectangleOrigin S := by
  intro U hp hl hr hdl hdr
  obtain ⟨hcut, -⟩ := origin_cut_of_factorization hβ hfac U hp hl hr hdl hdr
  obtain ⟨c, hc⟩ := hcut.vertex 0 0
  exact endsAt_of_startsAt_finite (T := U 0 0) (b := c) hc

/-- Theorem R(1) supplies the complete square needed by #675's twin
endpoint. The actual `Twin` and `EventualRange` remain inputs. -/
theorem no_twin_eventualRange_of_rectangleOrigin (hβ : 1 < S.β)
    (tw : Twin S) (hER : EventualRange S) (hrect : RectangleOrigin S) : False := by
  classical
  obtain ⟨-, -, hcl, hcr, hcomplete, -⟩ := theoremR hβ tw hER
  obtain ⟨b0, hb0, b1, hb1, hbne⟩ := Finset.one_lt_card.mp
    (show 1 < (periodicLetters S.lastLetter).card by omega)
  obtain ⟨a0, ha0, a1, ha1, hane⟩ := Finset.one_lt_card.mp
    (show 1 < (periodicLetters S.firstLetter).card by omega)
  let a : Fin 2 → Fin 3 := ![a0, a1]
  let b : Fin 2 → Fin 3 := ![b0, b1]
  have hba : ∀ i, b i ∈ periodicLetters S.lastLetter := by
    intro i
    fin_cases i
    · simpa [b] using hb0
    · simpa [b] using hb1
  have haa : ∀ j, a j ∈ periodicLetters S.firstLetter := by
    intro j
    fin_cases j
    · simpa [a] using ha0
    · simpa [a] using ha1
  have he : ∀ i j, (b i, a j) ∈ eventualEdges S.lastLetter S.firstLetter (legalSeams S) := by
    intro i j
    have hx : (b i, a j) ∈ periodicLetters S.lastLetter ×ˢ periodicLetters S.firstLetter :=
      Finset.mem_product.mpr ⟨hba i, haa j⟩
    exact Finset.mem_inter.mpr ⟨hx, hcomplete hx⟩
  exact no_complete_twin_rectangle hβ tw hrect a b
    (by simpa [a] using hane) (by simpa [b] using hbne) he

end Ternary
end Psc.RectangleGeometryBridgeDraft
