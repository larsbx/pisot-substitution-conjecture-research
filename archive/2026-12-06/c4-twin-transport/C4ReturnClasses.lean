import C4TwinAssembly

namespace Psc.C4ReturnClasses
open Function Set Filter Matrix Polynomial Module
open scoped Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerEvenTails Psc.PeriodicPartnerRealization
open Psc.PeriodicPartnerLocalTopology
open Psc.C4ActualEigenphases Psc.C4CommonCutWords
variable {S : LengthSubst (Fin 3)} (P : PisotData S)

/-- The bipartite adjacency relation is defined only by actually placed
consecutive tiles. Left vertices are starts, right vertices are ends. -/
def SeamLink (S : LengthSubst (Fin 3)) : Sum (Fin 3) (Fin 3) → Sum (Fin 3) (Fin 3) → Prop :=
  fun x y => ∃ a b : Fin 3, ∃ T : S.Hull, ∃ t : ℝ,
    x = Sum.inr a ∧ y = Sum.inl b ∧ (a,t) ∈ T.1 ∧ (b,t+S.ℓ a) ∈ T.1

abbrev ConnectedCut (S : LengthSubst (Fin 3)) := Relation.EqvGen (SeamLink S)

theorem placed_supertile (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
    (T : S.Hull) (c : Fin 3) (n : ℕ) :
    ∃ x : ℝ, ∀ p ∈ S.place (S.iterWord n c) x, p ∈ T.1 := by
  obtain ⟨d,x,hx⟩ := S.contains_supertile_of_level hβ.le T (e+n)
  obtain ⟨t,ht⟩ := hprim c d
  let y := x+S.β^n*t
  refine ⟨y,fun p hp => hx ?_⟩
  change (p.1,p.2 + -x) ∈ S.supertile d (e+n)
  apply S.shifted_supertile_subset ht n
  change (p.1,p.2 + -x + -(S.β^n*t)) ∈ S.supertile c n
  rw [S.supertile_eq_place]
  have hshift : S.place (S.iterWord n c) y =
      (S.place (S.iterWord n c) 0).map (fun q => (q.1,q.2+y)) := by
    simpa using S.place_add (S.iterWord n c) 0 y
  rw [hshift] at hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  change (_,_) ∈ S.place (S.iterWord n c) 0
  simpa [y,show q.2 + (x+S.β^n*t) + -x + -(S.β^n*t)=q.2 by ring] using hq

/-- Any real-valued assignment on seam components telescopes along
a literal word. A bounded cut indicator has bounded total discrepancy. -/
theorem seam_word_bound (F : Sum (Fin 3) (Fin 3) → ℝ)
    (hF : ∀ x y, SeamLink S x y → F x = F y)
    (hlo : ∀ x, 0 ≤ F x) (hhi : ∀ x, F x ≤ 1)
    {T : S.Hull} {w : List (Fin 3)} {x : ℝ}
    (hw : ∀ p ∈ S.place w x, p ∈ T.1) :
    |(w.map (fun a => F (Sum.inl a)-F (Sum.inr a))).sum| ≤ 1 := by
  have htel : ∀ a v x, (∀ p ∈ S.place (a::v) x, p ∈ T.1) →
      ∃ b, ((a::v).map (fun a => F (Sum.inl a)-F (Sum.inr a))).sum =
        F (Sum.inl a)-F (Sum.inr b) := by
    intro a v
    induction v generalizing a with
    | nil => intro x h; exact ⟨a,by simp⟩
    | cons b v ih =>
      intro x h
      have ha := h (a,x) (by simp [LengthSubst.place])
      have hb := h (b,x+S.ℓ a) (by simp [LengthSubst.place])
      have he := hF (Sum.inr a) (Sum.inl b) ⟨a,b,T,x,rfl,rfl,ha,hb⟩
      obtain ⟨c,hc⟩ := ih b (x+S.ℓ a)
        (fun p hp => h p (List.mem_cons_of_mem _ hp))
      refine ⟨c,?_⟩
      simp only [List.map_cons,List.sum_cons] at hc ⊢
      linarith
  cases w with
  | nil => simp
  | cons a v =>
    obtain ⟨b,hb⟩ := htel a v x hw
    rw [hb,abs_le]
    exact ⟨by linarith [hlo (Sum.inl a),hhi (Sum.inr b)],
      by linarith [hhi (Sum.inl a),hlo (Sum.inr b)]⟩

theorem word_count_dot (f : Fin 3 → ℝ) (w : List (Fin 3)) :
    (w.map f).sum = f ⬝ᵥ ab w := by
  induction w with
  | nil => simp [dotProduct,ab]
  | cons a w ih =>
    simp only [List.map_cons,List.sum_cons,ih,dotProduct,ab,List.count_cons,Nat.cast_add,mul_add]
    rw [Finset.sum_add_distrib,add_comm (f a)]
    congr 1
    symm
    calc
      _ = ∑ x : Fin 3, if a=x then f x else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases h : a=x <;> simp [h]
      _ = f a := by simp

theorem ab_iter (n : ℕ) (c : Fin 3) :
    ab (S.iterWord n c) = (mat S ^ n) *ᵥ Pi.single c 1 := by
  ext i
  rw [Matrix.mulVec_single_one]
  simp only [ab,count_iterWord]
  have hm : (S.incidence.map (Nat.castRingHom ℝ)) = mat S := by
    ext a b
    rfl
  rw [← hm,← Matrix.map_pow]
  rfl

/-- The normalized literal supertile counts tend to the actual Perron
frequency vector times the initial tile length. -/
theorem normalized_counts (hβ : 1 < S.β) (c : Fin 3) :
    Tendsto (fun n : ℕ => (S.β ^ n)⁻¹ • ab (S.iterWord n c)) atTop (𝓝 (S.ℓ c • P.u)) := by
  let v : Fin 3 → ℝ := Pi.single c 1
  have hproj : Tendsto (fun n : ℕ => (mat S ^ n) *ᵥ P.proj v) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => P.norm_pow_proj_le v n)
    have hh := ((tendsto_pow_atTop_nhds_zero_of_lt_one P.ρ_nonneg P.ρ_lt_one).const_mul P.C).mul_const ‖P.proj v‖
    simpa using hh
  have hinv : Tendsto (fun n : ℕ => (S.β ^ n)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt hβ).inv_tendsto_atTop
  have hh := (hinv.smul hproj).add (tendsto_const_nhds (x:=S.ℓ c • P.u) (f:=atTop))
  simp only [zero_smul,zero_add] at hh
  convert hh using 1
  funext n
  rw [ab_iter]
  change (S.β^n)⁻¹ • ((mat S ^ n) *ᵥ v) = _
  rw [P.pow_mulVec_proj,smul_sub,smul_smul,dot_single]
  have hb : S.β^n ≠ 0 := pow_ne_zero _ S.β_pos.ne'
  rw [show (S.β^n)⁻¹ * (S.β^n*S.ℓ c)=S.ℓ c by field_simp]
  abel

include P in
/-- Irreducible frequencies force the start and end of each letter
to be in the same equivalence class of actual seams. This is the
finite cut-component form of the full return-lattice argument. -/
theorem start_end_connected (hβ : 1 < S.β) (hi : Irreducible (incidenceQ S).charpoly)
    {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
    (T : S.Hull) (a : Fin 3) :
    ConnectedCut S (Sum.inl a) (Sum.inr a) := by
  classical
  let F : Sum (Fin 3) (Fin 3) → ℝ := fun x =>
    if ConnectedCut S (Sum.inl a) x then 1 else 0
  let f : Fin 3 → ℝ := fun b => F (Sum.inl b)-F (Sum.inr b)
  have hF (x y) (h : SeamLink S x y) : F x = F y := by
    have he := Relation.EqvGen.rel _ _ h
    have hh : ConnectedCut S (Sum.inl a) x ↔ ConnectedCut S (Sum.inl a) y :=
      ⟨fun h => Relation.EqvGen.trans _ _ _ h he,
       fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ he)⟩
    simp [F,hh]
  have hlo (x) : 0 ≤ F x := by dsimp [F]; split_ifs <;> norm_num
  have hhi (x) : F x ≤ 1 := by dsimp [F]; split_ifs <;> norm_num
  have hbound (n : ℕ) : |f ⬝ᵥ ab (S.iterWord n a)| ≤ 1 := by
    obtain ⟨x,hx⟩ := placed_supertile hβ hprim T a n
    rw [← word_count_dot]
    exact seam_word_bound F hF hlo hhi hx
  have hlim := normalized_counts P hβ a
  have hc : Continuous (fun v : Fin 3 → ℝ => f ⬝ᵥ v) := by
    unfold dotProduct
    fun_prop
  have hlim' := (hc.tendsto _).comp hlim
  have hzero : Tendsto (fun n : ℕ => f ⬝ᵥ ((S.β^n)⁻¹ • ab (S.iterWord n a))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (g:=fun n => (S.β^n)⁻¹) ?_
      ((tendsto_pow_atTop_atTop_of_one_lt hβ).inv_tendsto_atTop)
    intro n
    rw [dotProduct_smul,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr (pow_pos S.β_pos _))]
    simpa using mul_le_mul_of_nonneg_left (hbound n) (inv_nonneg.mpr (pow_nonneg S.β_pos.le _))
  have hz := tendsto_nhds_unique hlim' hzero
  have hdot : f ⬝ᵥ P.u = 0 := by
    change f ⬝ᵥ (S.ℓ a • P.u) = 0 at hz
    rw [dotProduct_smul,smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (S.ℓ_pos a).ne'
  let q : Fin 3 → ℚ := fun b =>
    (if ConnectedCut S (Sum.inl a) (Sum.inl b) then 1 else 0) -
    (if ConnectedCut S (Sum.inl a) (Sum.inr b) then 1 else 0)
  have hq (b : Fin 3) : (q b : ℝ) = f b := by dsimp [q,f,F]; split_ifs <;> norm_num
  have hlin := independent_frequencies P hi
  rw [Fintype.linearIndependent_iff] at hlin
  have hq0 : ∑ b : Fin 3, q b • P.u b = 0 := by
    simpa only [Rat.smul_def,hq,dotProduct] using hdot
  have ha := hlin q hq0 a
  by_contra hn
  have hr : ConnectedCut S (Sum.inl a) (Sum.inl a) := Relation.EqvGen.refl _
  simp [q,hr,hn] at ha

theorem letter_mem_of_place {w : List (Fin 3)} {x : ℝ} {p : Fin 3 × ℝ}
    (hp : p ∈ S.place w x) : p.1 ∈ w := by
  induction w generalizing x with
  | nil => simp [LengthSubst.place] at hp
  | cons a w ih =>
    rcases List.mem_cons.mp hp with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

include P in
/-- All starts are in the same seam-equivalence class, after the
start/end relation is proved. Primitivity realizes one word containing
every letter, not an arbitrary formal concatenation. -/
theorem starts_connected (hβ : 1 < S.β) (hi : Irreducible (incidenceQ S).charpoly)
    {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
    (T : S.Hull) (a b : Fin 3) :
    ConnectedCut S (Sum.inl a) (Sum.inl b) := by
  have hse := start_end_connected P hβ hi hprim T
  have hw : ∀ c v x, (∀ p ∈ S.place (c::v) x, p ∈ T.1) →
      ∀ d ∈ c::v, ConnectedCut S (Sum.inl c) (Sum.inl d) := by
    intro c v
    induction v generalizing c with
    | nil =>
      intro x h d hd
      simp at hd
      subst d
      exact Relation.EqvGen.refl _
    | cons k v ih =>
      intro x h d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Relation.EqvGen.refl _
      · have hc := h (c,x) (by simp [LengthSubst.place])
        have hk := h (k,x+S.ℓ c) (by simp [LengthSubst.place])
        have he : ConnectedCut S (Sum.inr c) (Sum.inl k) :=
          Relation.EqvGen.rel _ _ ⟨c,k,T,x,rfl,rfl,hc,hk⟩
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ (hse c) he)
          (ih k (x+S.ℓ c) (fun p hp => h p (List.mem_cons_of_mem _ hp)) d hd)
  obtain ⟨x,hx⟩ := placed_supertile hβ hprim T a e
  have hm (d : Fin 3) : d ∈ S.iterWord e a := by
    obtain ⟨t,ht⟩ := hprim d a
    rw [S.supertile_eq_place] at ht
    exact letter_mem_of_place ht
  obtain ⟨c,v,hcv⟩ := List.exists_cons_of_ne_nil (show S.iterWord e a ≠ [] from
    fun he => by simpa [he] using hm a)
  rw [hcv] at hx hm
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hw c v x hx a (hm a)))
    (hw c v x hx b (hm b))

end Psc.C4ReturnClasses
