import C4UniformRecognition

namespace Psc.C4StackSeparation
open Function Set Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerLocalRealization
open Psc.PeriodicPartnerEventualCoincidence Psc.C4StableUniqueness Psc.C4UniformRecognition
open Psc.CoincidenceRank Psc.C4RankTwoAnchor
variable {S : LengthSubst (Fin 3)} (hR : Bijective (inflateH (S := S)))

include hR in
/-- Recognition losses accumulate geometrically, so the required window
at level n is at most β^n times a single fixed physical radius. -/
theorem inflation_agree_descends (hβ : 1 < S.β) :
    ∃ D : ℝ, 0 < D ∧ ∀ (r : ℝ) (n : ℕ) (T U : S.Hull),
      Agree (S.β^n*(r+D)-D) (inflateH^[n] T) (inflateH^[n] U) →
      Agree r T U := by
  obtain ⟨C,hC,hmargin⟩ := desub_agree_margin hR hβ
  let D := C/(S.β-1)
  have hD : 0 < D := div_pos hC (by linarith)
  have hCD : C = (S.β-1)*D := by
    dsimp [D]
    rw [mul_comm,div_mul_cancel₀ _ (by linarith : S.β-1 ≠ 0)]
  refine ⟨D,hD,fun r n T U h => ?_⟩
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply'] at h
    have he : S.β^(n+1)*(r+D)-D = S.β*(S.β^n*(r+D)-D)+C := by
      rw [pow_succ',hCD]
      ring
    rw [he] at h
    have ha := hmargin _ _ _ h
    rw [desub_inflateH,desub_inflateH] at ha
    exact ih ha

/-- Every point eventually coincident implies that each compact physical
interval is covered by common tiles at one common inflation depth. -/
theorem compact_interval_level (T U : S.Hull)
    (hall : eventual S T.1 U.1 = univ) (r : ℝ) :
    ∃ n : ℕ, Icc (-r) r ⊆ Psc.PeriodicPartnerEventualCoincidence.level S T.1 U.1 n := by
  have hcover : Icc (-r) r ⊆ ⋃ n : ℕ, interior (Psc.PeriodicPartnerEventualCoincidence.level S T.1 U.1 n) := by
    change Icc (-r) r ⊆ eventual S T.1 U.1
    rw [hall]
    exact subset_univ _
  obtain ⟨f,hf⟩ := isCompact_Icc.elim_finite_subcover _ (fun _ => isOpen_interior) hcover
  refine ⟨f.sup id,fun x hx => ?_⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hf hx)
  obtain ⟨hmem,hint⟩ := mem_iUnion.mp hn
  exact level_mono S T.1 U.1 (Finset.le_sup (f:=id) hmem) (interior_subset hint)

/-- Cover by common tiles at depth n gives exact agreement on the
expanded open window, including all tiles meeting that window. -/
theorem agree_of_level_cover (T U : S.Hull) (r : ℝ) (n : ℕ)
    (h : Icc (-r) r ⊆ Psc.PeriodicPartnerEventualCoincidence.level S T.1 U.1 n) :
    Agree (S.β^n*r) (inflateH^[n] T) (inflateH^[n] U) := by
  intro p ⟨z,hzp,hz⟩
  have hpw : 0 < S.β^n := pow_pos S.β_pos _
  have hx : z/S.β^n ∈ Icc (-r) r := by
    refine ⟨(le_div_iff₀ hpw).mpr ?_,(div_le_iff₀ hpw).mpr ?_⟩
    · linarith [hz.1]
    · linarith [hz.2]
  obtain ⟨q,hqT,hqU,hqz⟩ := h hx
  rw [mul_div_cancel₀ _ hpw.ne'] at hqz
  have hT : q ∈ (inflateH^[n] T).1 := by rwa [val_inflate_iterate]
  have hU : q ∈ (inflateH^[n] U).1 := by rwa [val_inflate_iterate]
  constructor
  · intro hp
    have he := ((inflateH^[n] T).2.1 z).unique ⟨hp,hzp⟩ ⟨hT,hqz⟩
    exact he ▸ hU
  · intro hp
    have he := ((inflateH^[n] U).2.1 z).unique ⟨hp,hzp⟩ ⟨hU,hqz⟩
    exact he ▸ hT

include hR in
/-- Full eventual coincidence forces equality of the literal recognizable
tilings; no stack quotient, rank or Pisot input is required. -/
theorem eq_of_all_eventual (hβ : 1 < S.β) {T U : S.Hull}
    (hall : eventual S T.1 U.1 = univ) : T = U := by
  obtain ⟨D,hD,hback⟩ := inflation_agree_descends hR hβ
  apply Subtype.ext
  ext p
  let r := |p.2|+1
  obtain ⟨n,hn⟩ := compact_interval_level T U (hall) (r+D)
  have hag := agree_of_level_cover T U (r+D) n hn
  have hsmall := hback r n T U (agree_mono hag (by linarith))
  exact hsmall p ⟨p.2, ⟨le_rfl,by linarith [S.ℓ_pos p.1]⟩,
    ⟨by dsimp [r]; linarith [neg_abs_le p.2], by dsimp [r]; linarith [le_abs_self p.2]⟩⟩

/-- Exact interval rigidity between common cuts is the only remaining
geometric input to the stack-separation implication. -/
def IntervalRigid (S : LengthSubst (Fin 3)) (T U : S.Hull) : Prop :=
  ∀ a b : ℝ, a < b →
    (∃ c, (c,a) ∈ T.1) → (∃ c, (c,a) ∈ U.1) →
    (∃ c, (c,b) ∈ T.1) → (∃ c, (c,b) ∈ U.1) →
    S.AgreeOn (Ioo a b) T.1 U.1

/-- Common tiles at two points of one level bound an interval of
coincidence, when the actual inflated pair satisfies interval rigidity. -/
theorem level_interval (T U : S.Hull) (n : ℕ)
    (hR : IntervalRigid S (inflateH^[n] T) (inflateH^[n] U))
    {x y z : ℝ} (hx : x ∈ Psc.PeriodicPartnerEventualCoincidence.level S T.1 U.1 n)
    (hy : y ∈ Psc.PeriodicPartnerEventualCoincidence.level S T.1 U.1 n)
    (hxz : x ≤ z) (hzy : z ≤ y) :
    z ∈ Psc.PeriodicPartnerEventualCoincidence.level S T.1 U.1 n := by
  obtain ⟨p,hpT,hpU,hpx⟩ := hx
  obtain ⟨q,hqT,hqU,hqy⟩ := hy
  let A := inflateH^[n] T
  let B := inflateH^[n] U
  have hpA : p ∈ A.1 := by dsimp [A]; rwa [val_inflate_iterate]
  have hpB : p ∈ B.1 := by dsimp [B]; rwa [val_inflate_iterate]
  have hqA : q ∈ A.1 := by dsimp [A]; rwa [val_inflate_iterate]
  have hqB : q ∈ B.1 := by dsimp [B]; rwa [val_inflate_iterate]
  have hpw : 0 < S.β^n := pow_pos S.β_pos _
  by_cases h : S.β^n*z ∈ S.supp p
  · exact ⟨p,hpT,hpU,h⟩
  by_cases h' : S.β^n*z ∈ S.supp q
  · exact ⟨q,hqT,hqU,h'⟩
  have hl : p.2 < S.β^n*z := by
    change p.2 ≤ S.β^n*x ∧ S.β^n*x < p.2+S.ℓ p.1 at hpx
    have hle := mul_le_mul_of_nonneg_left hxz hpw.le
    by_contra! hle'
    apply h
    exact ⟨by linarith,by linarith [S.ℓ_pos p.1]⟩
  have hr : S.β^n*z < q.2 := by
    change q.2 ≤ S.β^n*y ∧ S.β^n*y < q.2+S.ℓ q.1 at hqy
    have hle := mul_le_mul_of_nonneg_left hzy hpw.le
    by_contra! hle'
    apply h'
    exact ⟨hle',by linarith⟩
  have hag := hR p.2 q.2 (hl.trans hr) ⟨p.1,by simpa using hpA⟩
    ⟨p.1,by simpa using hpB⟩ ⟨q.1,by simpa using hqA⟩ ⟨q.1,by simpa using hqB⟩
  let k := tileAt A (S.β^n*z)
  have hk := tileAt_spec A (S.β^n*z)
  have hkB := (hag k ⟨_,hk.2,⟨hl,hr⟩⟩).mp hk.1
  refine ⟨k,?_,?_,hk.2⟩
  · rw [← val_inflate_iterate]; exact hk.1
  · rw [← val_inflate_iterate]; exact hkB

include hR in
/-- Dense eventual coincidence and interval rigidity at each forward
level imply full eventual coincidence and therefore literal equality. -/
theorem eq_of_dense_eventual_interval_rigid (hβ : 1 < S.β) {T U : S.Hull}
    (hd : Dense (eventual S T.1 U.1))
    (hinterval : ∀ n : ℕ, IntervalRigid S (inflateH^[n] T) (inflateH^[n] U)) :
    T = U := by
  apply eq_of_all_eventual hR hβ
  apply eq_univ_of_forall
  intro z
  obtain ⟨x,hx,hxz⟩ := hd.exists_mem_open isOpen_Iio (show (Iio z).Nonempty from ⟨z-1,by change z-1 < z; linarith⟩)
  obtain ⟨y,hy,hzy⟩ := hd.exists_mem_open isOpen_Ioi (show (Ioi z).Nonempty from ⟨z+1,by change z < z+1; linarith⟩)
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp hy
  let n := max j k
  have hxn := level_mono S T.1 U.1 (le_max_left j k) (interior_subset hj)
  have hyn := level_mono S T.1 U.1 (le_max_right j k) (interior_subset hk)
  refine mem_iUnion.mpr ⟨n, interior_maximal ?_ isOpen_Ioo ⟨hxz,hzy⟩⟩
  intro w hw
  exact level_interval T U n (hinterval n) hxn hyn hw.1.le hw.2.le

/-- The same-fibre dense-eventual relation is invariant under forward
inflation. It suffices to prove rigidity of intervals for pairs in that relation
at a single level, not an independent premise for each iterate. -/
theorem stack_separation_of_interval_rigidity (P : PisotData S) (hβ : 1 < S.β)
    (hinterval : ∀ T U : S.Hull, realize P hR T = realize P hR U →
      Dense (eventual S T.1 U.1) → IntervalRigid S T U)
    (T U : LocalHull S) (hf : realizeLocal P hR T = realizeLocal P hR U)
    (hd : Dense (eventual S T.toHull.1 U.toHull.1)) : T = U := by
  apply LocalHull.ext
  apply eq_of_dense_eventual_interval_rigid hR hβ hd
  intro n
  apply hinterval
  · have h : realize P hR T.toHull = realize P hR U.toHull := hf
    induction n with
    | zero => exact h
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',realize_inflate,realize_inflate,ih]
  · rw [val_inflate_iterate, val_inflate_iterate]
    exact dense_inflate_iterate S hd n

/-- Rank-two partner uniqueness now needs only the literal same-stack
interval rigidity input. The exhaustion and recognizability steps are proved. -/
theorem stable_unique_of_interval_rigidity (P : PisotData S) (hβ : 1 < S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
    (hrank : @HasCoincidenceRank _ _ (hullUniformity S)
      (PeriodicPartnerLocalTopology.translate S) (realizeLocal P hR) 2)
    (hinterval : ∀ T U : S.Hull, realize P hR T = realize P hR U →
      Dense (eventual S T.1 U.1) → IntervalRigid S T U) :
    UniquePartner (StableRel P hR) :=
  stable_unique_of_stack_separation P hR hβ hprim hrank
    (stack_separation_of_interval_rigidity hR P hβ hinterval)

end Psc.C4StackSeparation
