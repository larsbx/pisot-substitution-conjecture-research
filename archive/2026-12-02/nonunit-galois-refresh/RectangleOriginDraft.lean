/- Candidate only, outside the governed proof bank. Compile after PaddedRectangleDraft and the
   #675 RectangleCandidate.
   The geometric half of literal padding: four inflation-periodic tilings whose rows share left
   rays and whose columns share right rays have a common vertex at the origin, once every padded
   rectangle factors literally. Under an irreducible nonunit incidence it does, which proves #675's
   `RectangleOrigin` and closes `no_complete_twin_rectangle` up to the `Twin` input. -/
import PaddedRectangleDraft
import RectangleCandidate

namespace Psc.RectangleOriginDraft
open Function Set Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerEvenTails Psc.PaddedRectangleDraft

section Tiling
variable {α : Type*} {L : LengthSubst α}

/-- Every tiling has a vertex at or left of any point. -/
theorem exists_vertex_le {T : Set (α × ℝ)} (hT : L.IsTiling T) (x : ℝ) :
    ∃ a, a ≤ x ∧ ∃ c, (c, a) ∈ T := by
  obtain ⟨p, ⟨hp, hx⟩, -⟩ := hT x
  exact ⟨p.2, hx.1, p.1, hp⟩

/-- Every tiling has a vertex at or right of any point. -/
theorem exists_vertex_ge {T : Set (α × ℝ)} (hT : L.IsTiling T) (x : ℝ) :
    ∃ b, x ≤ b ∧ ∃ c, (c, b) ∈ T := by
  obtain ⟨p, ⟨hp, hx⟩, -⟩ := hT x
  exact ⟨_, hx.2.le, start_after hT hp⟩

/-- **Common left vertex.** Tilings that agree left of `y` share a vertex `a < min y 0`. -/
theorem common_left_vertex {T U : Set (α × ℝ)} (hT : L.IsTiling T) {y : ℝ}
    (h : L.AgreeOn (Iio y) T U) :
    ∃ a, a < 0 ∧ L.AgreeOn (Iio a) T U ∧ (∃ c, (c, a) ∈ T) ∧ ∃ c, (c, a) ∈ U := by
  obtain ⟨a, ha, c, hc⟩ := exists_vertex_le hT (min y 0 - 1)
  have hay : a < y := by linarith [min_le_left y 0]
  refine ⟨a, by linarith [min_le_right y 0], h.mono (Iio_subset_Iio hay.le), ⟨c, hc⟩, c,
    (h _ ⟨a, ⟨le_rfl, by simpa using L.ℓ_pos c⟩, hay⟩).mp hc⟩

/-- **Common right vertex.** Tilings that agree right of `y` share a vertex `b ≥ max y 0`. -/
theorem common_right_vertex {T U : Set (α × ℝ)} (hT : L.IsTiling T) {y : ℝ}
    (h : L.AgreeOn (Ioi y) T U) :
    ∃ b, 0 ≤ b ∧ L.AgreeOn (Ioi b) T U ∧ (∃ c, (c, b) ∈ T) ∧ ∃ c, (c, b) ∈ U := by
  obtain ⟨b, hb, c, hc⟩ := exists_vertex_ge hT (max y 0)
  have hyb : y ≤ b := (le_max_left y 0).trans hb
  refine ⟨b, (le_max_right y 0).trans hb, h.mono (Ioi_subset_Ioi hyb), ⟨c, hc⟩, c,
    (h _ (L.supp_inter_Ioi (by linarith [L.ℓ_pos c]))).mp hc⟩

theorem agree_symm {W : Set ℝ} {T U : Set (α × ℝ)} (h : L.AgreeOn W T U) : L.AgreeOn W U T :=
  fun p hp => (h p hp).symm

/-- **Left extension.** Agreement left of `a`, and a common word placed at `a`, give agreement
left of the word's end. -/
theorem agree_left_extend {T U : Set (α × ℝ)} (hT : L.IsTiling T) (hU : L.IsTiling U) {a : ℝ}
    (h : L.AgreeOn (Iio a) T U) {w : List α} (hwT : ∀ q ∈ L.place w a, q ∈ T)
    (hwU : ∀ q ∈ L.place w a, q ∈ U) : L.AgreeOn (Iio (a + (w.map L.ℓ).sum)) T U := by
  have side : ∀ {T U : Set (α × ℝ)}, L.IsTiling T → L.AgreeOn (Iio a) T U →
      (∀ q ∈ L.place w a, q ∈ T) → (∀ q ∈ L.place w a, q ∈ U) →
      ∀ p, (L.supp p ∩ Iio (a + (w.map L.ℓ).sum)).Nonempty → p ∈ T → p ∈ U := by
    intro T U hT h hwT hwU p ⟨z, hz, hzW⟩ hp
    by_cases hpa : p.2 < a
    · exact (h p ⟨p.2, by simp [LengthSubst.supp, L.ℓ_pos p.1], hpa⟩).mp hp
    exact mem_of_word hT hwT hwU hp (not_lt.mp hpa) (lt_of_le_of_lt hz.1 hzW)
  exact fun p hp => ⟨side hT h hwT hwU p hp, side hU (agree_symm h) hwU hwT p hp⟩

/-- **Right extension.** Agreement right of `b`, and a common word placed at `z` ending at `b`,
give agreement right of `z`. -/
theorem agree_right_extend {T U : Set (α × ℝ)} (hT : L.IsTiling T) (hU : L.IsTiling U) {b z : ℝ}
    (h : L.AgreeOn (Ioi b) T U) {w : List α} (hwT : ∀ q ∈ L.place w z, q ∈ T)
    (hwU : ∀ q ∈ L.place w z, q ∈ U) (hzb : z + (w.map L.ℓ).sum = b) :
    L.AgreeOn (Ioi z) T U := by
  have side : ∀ {T U : Set (α × ℝ)}, L.IsTiling T → L.AgreeOn (Ioi b) T U →
      (∀ q ∈ L.place w z, q ∈ T) → (∀ q ∈ L.place w z, q ∈ U) →
      ∀ p, (L.supp p ∩ Ioi z).Nonempty → p ∈ T → p ∈ U := by
    intro T U hT h hwT hwU p ⟨x, hx, hxz⟩ hp
    by_cases hpb : b < p.2 + L.ℓ p.1
    · exact (h p (L.supp_inter_Ioi hpb)).mp hp
    have hzp : z ≤ p.2 := by
      by_contra hlt
      rw [not_le] at hlt
      cases w with
      | nil => simp at hzb; linarith [hx.2, hxz.out]
      | cons c w =>
        have hc := hwT (c, z) (by simp [LengthSubst.place])
        have := congrArg Prod.snd ((hT z).unique ⟨hp, hlt.le, by linarith [hx.2, hxz.out]⟩
          ⟨hc, le_rfl, by simpa using L.ℓ_pos c⟩)
        simp only at this
        linarith
    exact mem_of_word hT hwT hwU hp hzp (by linarith [L.ℓ_pos p.1])
  exact fun p hp => ⟨side hT h hwT hwU p hp, side hU (agree_symm h) hwU hwT p hp⟩

/-- One cell: the word between two vertices of an inflation-fixed tiling, with its pads. -/
theorem cell [Finite α] {T : Set (α × ℝ)} (hT : L.IsTiling T) (hfix : L.inflate T = T)
    (hβ : 1 ≤ L.β) {a b : ℝ} (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (hav : ∃ c, (c, a) ∈ T)
    (hbv : ∃ c, (c, b) ∈ T) :
    ∃ u l r, (∀ q ∈ L.place u a, q ∈ T) ∧ a + (u.map L.ℓ).sum = b ∧
      (∀ q ∈ L.place l (L.β * a), q ∈ T) ∧ L.β * a + (l.map L.ℓ).sum = a ∧
      (∀ q ∈ L.place r b, q ∈ T) ∧ b + (r.map L.ℓ).sum = L.β * b ∧
      u.flatMap L.σ = l ++ u ++ r := by
  obtain ⟨u, hu, hsum⟩ := exists_word hT (ha0.trans hb0) hav hbv
  obtain ⟨l, r, h⟩ := inflate_word hT hfix hβ ha0 hb0 hu hsum hav hbv
  exact ⟨u, l, r, hu, hsum, h⟩

/-- **The cut is at the origin.** Let four inflation-fixed tilings `T i j` agree along each row
on a left ray and along each column on a right ray, with `T 0 0` different from its row and column
neighbours. If every rectangle of words padded by `L` factors literally, then a tile of `T 0 0`
ends at the origin. -/
theorem cut_at_origin [Finite α] [Nonempty α] (hβ : 1 < L.β)
    (hfac : ∀ (u : Fin 2 → Fin 2 → List α) (l r : Fin 2 → List α),
      (∀ i j, (u i j).flatMap L.σ = l i ++ u i j ++ r j) →
      ∃ p q : Fin 2 → List α, ∀ i j, u i j = p i ++ q j)
    (T : Fin 2 → Fin 2 → Set (α × ℝ)) (hT : ∀ i j, L.IsTiling (T i j))
    (hf : ∀ i j, L.inflate (T i j) = T i j)
    (hrow : ∀ i, ∃ y, L.AgreeOn (Iio y) (T i 0) (T i 1))
    (hcol : ∀ j, ∃ y, L.AgreeOn (Ioi y) (T 0 j) (T 1 j))
    (hdl : T 0 0 ≠ T 0 1) (hdr : T 0 0 ≠ T 1 0) : ∃ b, (b, -L.ℓ b) ∈ T 0 0 := by
  -- Common vertices: `a i < 0` on each row's left ray, `b j ≥ 0` on each column's right ray.
  choose a ha0 hagl hav0 hav1 using fun i => common_left_vertex (hT i 0) (hrow i).choose_spec
  choose b hb0 hagr hbv0 hbv1 using fun j => common_right_vertex (hT 0 j) (hcol j).choose_spec
  have hav : ∀ i j, ∃ c, (c, a i) ∈ T i j := by
    intro i j; fin_cases j
    · exact hav0 i
    · exact hav1 i
  have hbv : ∀ i j, ∃ c, (c, b j) ∈ T i j := by
    intro i j; fin_cases i
    · exact hbv0 j
    · exact hbv1 j
  -- The padded words of the four cells.
  choose u l r hu husum hl hlsum hr hrsum himg using fun i j =>
    cell (hT i j) (hf i j) hβ.le (ha0 i).le (hb0 j) (hav i j) (hbv i j)
  have hlpad : ∀ i j, l i j = l i 0 := by
    intro i j; fin_cases j
    · rfl
    · exact (left_pads (hT i 1) (hagl i) (hl i 0) (hl i 1) (hlsum i 0) (hlsum i 1)).symm
  have hrpad : ∀ i j, r i j = r 0 j := by
    intro i j; fin_cases i
    · rfl
    · exact (right_pads (hT 1 j) (hagr j) (hr 0 j) (hr 1 j) (hrsum 0 j) (hrsum 1 j)).symm
  obtain ⟨p, q, hpq⟩ := hfac u (fun i => l i 0) (fun j => r 0 j) fun i j => by
    rw [himg, hlpad, hrpad]
  -- The common cut.
  obtain ⟨z, hzl, hzr⟩ := Psc.MatrixRectangleDraft.rectangle_cut a b
    (fun i => ((p i).map L.ℓ).sum) (fun j => ((q j).map L.ℓ).sum) fun i j => by
      have := husum i j
      rw [hpq, List.map_append, List.sum_append] at this
      linarith
  have hplace : ∀ i j, (∀ x ∈ L.place (p i) (a i), x ∈ T i j) ∧
      ∀ x ∈ L.place (q j) z, x ∈ T i j := by
    intro i j
    have h := hu i j
    rw [hpq, L.place_append, hzl] at h
    exact ⟨fun x hx => h x (List.mem_append_left _ hx), fun x hx => h x (List.mem_append_right _ hx)⟩
  have hleft : L.AgreeOn (Iio z) (T 0 0) (T 0 1) := by
    have := agree_left_extend (hT 0 0) (hT 0 1) (hagl 0) (hplace 0 0).1 (hplace 0 1).1
    rwa [hzl] at this
  have hright : L.AgreeOn (Ioi z) (T 0 0) (T 1 0) :=
    agree_right_extend (hT 0 0) (hT 1 0) (hagr 0) (hplace 0 0).2 (hplace 1 0).2
      (by linarith [hzr 0])
  have hz : z = 0 := RectangleGeometryDraft.separator_zero T hf hβ hleft hright hdl hdr
  -- The row word `p 0` runs from `a 0 < 0` to `z = 0`, so it is nonempty and its last tile ends
  -- at the origin.
  have hp0 : p 0 ≠ [] := by
    intro he
    have := hzl 0
    rw [he] at this
    simp at this
    linarith [ha0 0]
  refine ⟨(p 0).getLast hp0, ?_⟩
  have := (hplace 0 0).1 _ (L.place_last hp0 (a 0))
  rwa [hzl, hz, zero_sub] at this

end Tiling

section Hull
open Psc.PeriodicPartnerHull.TwinRectangleEndpointDraft Psc.PeriodicPartnerReflection
open Psc.PeriodicPartnerDynamics Psc.PeriodicPartnerSelection Psc.PeriodicPartnerFixedPointHull
open Psc.PeriodicPartnerFixedPointParity Psc.PeriodicPartnerFixedPointClassification

/-- Padded rectangles of a hull substitution factor literally, at every positive power. -/
theorem padded_rectangle_factors_hull (S : LengthSubst (Fin 3))
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hdet : 1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖) {n : ℕ} (hn : 0 < n)
    (u : Fin 2 → Fin 2 → List (Fin 3)) (l r : Fin 2 → List (Fin 3))
    (hpad : ∀ i j, (u i j).flatMap (S.iterWord n) = l i ++ u i j ++ r j) :
    ∃ p q : Fin 2 → List (Fin 3), ∀ i j, u i j = p i ++ q j := by
  have e : S.incidence.map (Nat.cast : ℕ → ℚ) = incQ S.σ := by
    ext b a; simp [incQ, LengthSubst.incidence]
  rw [e] at hM hdet
  exact padded_rectangle_factors S.σ hM hdet hn l r
    (fun i j => by rw [iter, ← flatMap_iterWord, hpad])

theorem inflateH_iterate_val (S : LengthSubst (Fin 3)) (T : S.Hull) (n : ℕ) :
    ((inflateH (S := S))^[n] T).1 = S.inflate^[n] T.1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply', inflateH, ih]

/-- **`RectangleOrigin` under an irreducible nonunit incidence.** -/
theorem rectangleOrigin_of_nonunit {S : LengthSubst (Fin 3)} (hβ : 1 < S.β)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hdet : 1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖) : RectangleOrigin S := by
  intro U hper hleft hright hdl hdr
  -- A common inflation period `N`.
  choose n hn hfix using hper
  let N := ∏ k : Fin 2 × Fin 2, n k.1 k.2
  have hN : 0 < N := Finset.prod_pos fun k _ => hn k.1 k.2
  have hfixN : ∀ i j, (S.pow N).inflate (U i j).1 = (U i j).1 := by
    intro i j
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun k : Fin 2 × Fin 2 => n k.1 k.2)
      (Finset.mem_univ (i, j))
    have h : (inflateH (S := S))^[N] (U i j) = U i j := by
      change IsPeriodicPt _ N _
      rw [show N = n i j * k from hk]
      exact (hfix i j).mul_const k
    rw [inflate_pow, ← inflateH_iterate_val, h]
  have hβN : 1 < (S.pow N).β := one_lt_pow₀ hβ hN.ne'
  obtain ⟨b, hb⟩ := cut_at_origin (L := S.pow N) hβN
    (fun u l r h => padded_rectangle_factors_hull S hM hdet hN u l r h)
    (fun i j => (U i j).1) (fun i j => (U i j).2.1) hfixN
    (fun i => (hleft i)) (fun j => (hright j))
    (fun h => hdl (Subtype.ext h)) (fun h => hdr (Subtype.ext h))
  refine ⟨b, ?_⟩
  show (b, 0 - S.ℓ b) ∈ (U 0 0).1
  rw [zero_sub]
  exact hb

/-- **No complete twin rectangle under an irreducible nonunit incidence.** Four eventual edges
`(b i, a j)` with distinct rows and columns contradict the twin involution. -/
theorem no_complete_twin_rectangle_nonunit {S : LengthSubst (Fin 3)} (hβ : 1 < S.β)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hdet : 1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖) (tw : Twin S)
    (a b : Fin 2 → Fin 3) (ha : a 0 ≠ a 1) (hb : b 0 ≠ b 1)
    (he : ∀ i j, (b i, a j) ∈ eventualEdges S.lastLetter S.firstLetter (legalSeams S)) : False :=
  no_complete_twin_rectangle hβ tw (rectangleOrigin_of_nonunit hβ hM hdet) a b ha hb he

/-- An irreducible characteristic polynomial has nonzero constant term. -/
theorem det_ne_zero_of_irreducible {A : Matrix (Fin 3) (Fin 3) ℚ} (h : Irreducible A.charpoly) :
    A.det ≠ 0 := by
  intro h0
  have hc : A.charpoly.coeff 0 = 0 := by
    have := A.det_eq_sign_charpoly_coeff
    rw [h0] at this
    simpa using this.symm
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc
  rcases h.isUnit_or_isUnit hq with hX | hu
  · exact Polynomial.not_isUnit_X hX
  · have h3 := A.charpoly_natDegree_eq_dim
    rw [hq, Polynomial.natDegree_mul Polynomial.X_ne_zero hu.ne_zero,
      Polynomial.natDegree_eq_zero_of_isUnit hu] at h3
    simp at h3

/-- An even determinant with irreducible characteristic polynomial has absolute value above one. -/
theorem one_lt_norm_det {S : LengthSubst (Fin 3)}
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (heven : Even (S.incidence.map (Nat.castRingHom ℤ)).det) :
    1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖ := by
  have e : (S.incidence.map (Nat.cast : ℕ → ℚ)).det =
      ((S.incidence.map (Nat.castRingHom ℤ)).det : ℚ) := by
    rw [show S.incidence.map (Nat.cast : ℕ → ℚ) =
        (Int.castRingHom ℚ).mapMatrix (S.incidence.map (Nat.castRingHom ℤ)) by ext; simp]
    exact ((Int.castRingHom ℚ).map_det _).symm
  obtain ⟨k, hk⟩ := heven
  generalize (S.incidence.map (Nat.castRingHom ℤ)).det = d at e hk
  have hd : d ≠ 0 := fun h => det_ne_zero_of_irreducible hM (by rw [e, h]; simp)
  have h2 : (2 : ℤ) ≤ |d| := by rcases abs_cases d with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rw [h1] <;> omega
  have h2' : (2 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast h2
  rw [e, show ((d : ℚ) : ℂ) = (d : ℂ) by push_cast; rfl, Complex.norm_intCast]
  linarith

/-- **No rank-two residue on the hull.** Under the twin and eventual-range inputs, a ternary
length substitution with `β > 1` does not have an irreducible incidence. Theorem R supplies the
complete square of periodic seams and an even determinant; irreducibility makes the determinant
nonzero, so `|det| ≥ 2`, and the complete twin rectangle is excluded. -/
theorem no_rank_two_residue {S : LengthSubst (Fin 3)} (hβ : 1 < S.β)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly) (tw : Twin S)
    (hER : EventualRange S) : False := by
  obtain ⟨-, -, hcl, hcf, hcomplete, hpar⟩ := theoremR hβ tw hER
  obtain ⟨-, hdet2, -⟩ := hpar
  obtain ⟨b0, b1, hb, hB⟩ := Finset.card_eq_two.mp hcl
  obtain ⟨a0, a1, ha, hA⟩ := Finset.card_eq_two.mp hcf
  refine no_complete_twin_rectangle_nonunit hβ hM (one_lt_norm_det hM hdet2) tw ![a0, a1]
    ![b0, b1] ha hb fun i j => ?_
  have hmem : (![b0, b1] i, ![a0, a1] j) ∈
      periodicLetters S.lastLetter ×ˢ periodicLetters S.firstLetter := by
    rw [hB, hA]; fin_cases i <;> fin_cases j <;> simp
  exact Finset.mem_inter.mpr ⟨hmem, hcomplete hmem⟩

end Hull
end Psc.RectangleOriginDraft
