import C4CommonCutWords

namespace Psc.C4StrictCarrier
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerEvenTails
open Psc.CoincidenceRank Psc.C4RankTwoAnchor Psc.C4StableUniqueness
open Psc.C4ActualEigenphases Psc.C4IntervalWords Psc.C4CommonCutRecurrence Psc.C4CommonCutWords
open Psc.Binomial Psc.Reduction Psc.StrictSystem
open Matrix Polynomial
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

def Carrier (h : UniquePartner (StableRel P hR)) : Set (List (Fin 3) × List (Fin 3)) :=
  {p | ∃ T : LocalHull S, ∃ a b : ℝ, Consecutive T (partner h T) a b ∧
    Reads T.toHull a b p.1 ∧ Reads (partner h T).toHull a b p.2}

theorem read_start {T : S.Hull} {a b : ℝ} {w : List (Fin 3)}
    (h : Reads T a b w) (hw : w ≠ []) : ∃ c, (c,a) ∈ T.1 := by
  obtain ⟨c,v,rfl⟩ := List.exists_cons_of_ne_nil hw
  exact ⟨c,h.2 _ (by simp [LengthSubst.place])⟩

theorem read_end {T : S.Hull} {a b : ℝ} {w : List (Fin 3)}
    (h : Reads T a b w) (hw : w ≠ []) : ∃ c, (c,b) ∈ T.1 := by
  have hm := h.2 _ (S.place_last hw a)
  obtain ⟨c,hc⟩ := start_after T.2.1 hm
  refine ⟨c,?_⟩
  change (c,a+(w.map S.ℓ).sum-S.ℓ (w.getLast hw)+S.ℓ (w.getLast hw)) ∈ T.1 at hc
  rwa [sub_add_cancel,h.1] at hc

theorem read_inflate {T : S.Hull} {a b : ℝ} {w : List (Fin 3)}
    (h : Reads T a b w) : Reads (inflateH T) (S.β*a) (S.β*b) (subst S.σ w) := by
  change Reads (inflateH T) _ _ (w.flatMap S.σ)
  refine ⟨?_,place_flatMap_subset h.2⟩
  rw [sum_flatMap,← mul_add,h.1]

theorem read_middle {T : S.Hull} {a b : ℝ} {p u q : List (Fin 3)}
    (h : Reads T a b (p++u++q)) :
    Reads T (a+(p.map S.ℓ).sum) (a+(p.map S.ℓ).sum+(u.map S.ℓ).sum) u := by
  refine ⟨rfl,fun z hz => h.2 z ?_⟩
  rw [LengthSubst.place_append,List.mem_append,LengthSubst.place_append,List.mem_append]
  exact Or.inl (Or.inr hz)

theorem track_length_eq (xs : List (List (Fin 3) × List (Fin 3)))
    (h : ∀ p ∈ xs, Equiv1 p.1 p.2) :
    ((xs.flatMap Prod.fst).map S.ℓ).sum = ((xs.flatMap Prod.snd).map S.ℓ).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append]
    rw [((equiv1_iff_perm.mp (h x (by simp))).map S.ℓ).sum_eq,
      ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]

theorem carrier_child (hβ : 1 < S.β) (hind : LinearIndependent ℚ S.ℓ)
    (h : UniquePartner (StableRel P hR)) {p U : List (Fin 3) × List (Fin 3)}
    (hp : p ∈ Carrier P hR h) (hU : U ∈ red (subst S.σ p.1) (subst S.σ p.2)) :
    U ∈ Carrier P hR h := by
  obtain ⟨T,a,b,hc,hu,hv⟩ := hp
  have hbal := equiv1_subst S.σ (consecutive_isBlock hind hc hu hv).2.1
  have hblock := red_isBlock hbal U hU
  obtain ⟨bs,cs,hs⟩ := List.append_of_mem hU
  have ht := red_top hbal.length_eq
  have hb := red_bot hbal.length_eq
  rw [hs] at ht hb
  have ht' : subst S.σ p.1 = bs.flatMap Prod.fst ++ U.1 ++ cs.flatMap Prod.fst := by
    simpa [List.flatMap_def,List.append_assoc] using ht.symm
  have hb' : subst S.σ p.2 = bs.flatMap Prod.snd ++ U.2 ++ cs.flatMap Prod.snd := by
    simpa [List.flatMap_def,List.append_assoc] using hb.symm
  have hpre : ((bs.flatMap Prod.fst).map S.ℓ).sum = ((bs.flatMap Prod.snd).map S.ℓ).sum :=
    track_length_eq bs (fun x hx => (red_isBlock hbal x (by rw [hs]; simp [hx])).2.1)
  have hlen : (U.1.map S.ℓ).sum = (U.2.map S.ℓ).sum :=
    ((equiv1_iff_perm.mp hblock.2.1).map S.ℓ).sum_eq
  let T' := PeriodicPartnerLocalTopology.inflate S T
  have hc' : PeriodicPartnerLocalTopology.inflate S (partner h T) = partner h T' :=
    (stable_partner_fields P hR hβ h).2.2.2.1 T
  have hu' := read_inflate hu
  have hv' := read_inflate hv
  change Reads T'.toHull _ _ _ at hu'
  change Reads (PeriodicPartnerLocalTopology.inflate S (partner h T)).toHull _ _ _ at hv'
  rw [hc'] at hv'
  rw [ht'] at hu'
  rw [hb'] at hv'
  have r1 := read_middle hu'
  have r2 := read_middle hv'
  rw [← hpre,← hlen] at r2
  have hn2 : U.2 ≠ [] := by
    intro he
    apply hblock.1
    apply List.length_eq_zero_iff.mp
    rw [hblock.2.1.length_eq,he]
    rfl
  refine ⟨T',_,_,⟨?_,⟨read_start r1 hblock.1,read_start r2 hn2⟩,
    ⟨read_end r1 hblock.1,read_end r2 hn2⟩,fun x hax hxb hcut =>
      no_internal_cut_of_isBlock hind hblock r1 r2 hax hxb hcut⟩,r1,r2⟩
  linarith [S.sum_pos hblock.1]

theorem length_lower_bound (w : List (Fin 3)) :
    (w.length:ℝ)*minLen S ≤ (w.map S.ℓ).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.length_cons,Nat.cast_succ,add_mul,one_mul,List.map_cons,List.sum_cons]
    linarith [minLen_le (S:=S) a]

/-- One actual shared start vertex in a continuous stable twin system forces
a finite nonempty strict system closed under every literal reduction child. -/
theorem exists_strictSystem_of_shared_vertex (hβ : 1 < S.β)
    (hi : Irreducible (incidenceQ S).charpoly) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
    (h : UniquePartner (StableRel P hR))
    (ha : ∃ A : LocalHull S, CommonCut A (partner h A) 0) :
    ∃ C : Finset (List (Fin 3) × List (Fin 3)), StrictSystem S.σ C := by
  classical
  have hind := length_independent P hi
  obtain ⟨K,hK,hd⟩ := commonCut_relatively_dense P hR hβ hprim h ha
  obtain ⟨n,hn⟩ := exists_nat_gt (2*K/minLen S)
  have hbnd := (div_lt_iff₀ (minLen_pos (S:=S))).mp hn
  have hfinite : (Carrier P hR h).Finite := by
    apply ((List.finite_length_le (Fin 3) n).prod (List.finite_length_le (Fin 3) n)).subset
    intro p hp
    obtain ⟨T,a,b,hc,hu,hv⟩ := hp
    have hg := consecutive_gap_bound K (hd T) hc
    constructor <;> change _ ≤ n
    · have hh : (p.1.length:ℝ)*minLen S < (n:ℝ)*minLen S := by
        linarith [length_lower_bound (S:=S) p.1,hu.1]
      have hlt : (_ : ℝ) < (n : ℝ) := (lt_of_mul_lt_mul_right hh (minLen_pos (S:=S)).le)
      exact_mod_cast hlt.le
    · have hh : (p.2.length:ℝ)*minLen S < (n:ℝ)*minLen S := by
        linarith [length_lower_bound (S:=S) p.2,hv.1]
      have hlt : (_ : ℝ) < (n : ℝ) := (lt_of_mul_lt_mul_right hh (minLen_pos (S:=S)).le)
      exact_mod_cast hlt.le
  refine ⟨hfinite.toFinset,⟨?_,?_,?_,?_⟩⟩
  · obtain ⟨A,hA⟩ := ha
    obtain ⟨b,hc⟩ := exists_next_commonCut P hR hβ K hK (hd A) hA
    obtain ⟨u,hu⟩ := reads_exists A.toHull 0 b hc.1.le hc.2.1.1 hc.2.2.1.1
    obtain ⟨v,hv⟩ := reads_exists (partner h A).toHull 0 b hc.1.le hc.2.1.2 hc.2.2.1.2
    exact ⟨(u,v),hfinite.mem_toFinset.mpr ⟨A,0,b,hc,hu,hv⟩⟩
  · intro p hp
    obtain ⟨T,a,b,hc,hu,hv⟩ := hfinite.mem_toFinset.mp hp
    exact consecutive_isBlock hind hc hu hv
  · intro p hp he
    obtain ⟨T,a,b,hc,hu,hv⟩ := hfinite.mem_toFinset.mp hp
    have hn := (consecutive_isBlock hind hc hu hv).1
    obtain ⟨c,w,hw⟩ := List.exists_cons_of_ne_nil hn
    have hm : (c,a) ∈ S.place p.1 a := by rw [hw]; simp [LengthSubst.place]
    exact (partner_spec h T 0).2 _ (hu.2 _ hm) (hv.2 _ (he ▸ hm))
  · intro p hp U hU
    exact hfinite.mem_toFinset.mpr (carrier_child P hR hβ hind h (hfinite.mem_toFinset.mp hp) hU)

end Psc.C4StrictCarrier
