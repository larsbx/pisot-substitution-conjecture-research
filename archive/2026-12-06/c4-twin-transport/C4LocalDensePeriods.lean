import C4StackInverseLimit

namespace Psc.C4LocalDensePeriods
open Function Set Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.PeriodicPartnerEventualCoincidence
open Psc.C4CollarStackLink Psc.C4CollarChainBound Psc.C4ChainFibreBinding
variable {S : LengthSubst (Fin 3)}

abbrev tr (t : ℝ) (T : LocalHull S) := PeriodicPartnerLocalTopology.translate S t T

theorem localDense_mono {r R : ℝ} {A B : LocalHull S}
    (hr : r≤R) (h : LocalDense R A B) : LocalDense r A B := by
  intro V hV hn hs
  exact h V hV hn (fun x hx => ⟨by linarith [(hs hx).1],by linarith [(hs hx).2]⟩)

theorem localDense_agree {r : ℝ} {A B C D : LocalHull S}
    (hAB : Agree r A.toHull B.toHull) (hCD : Agree r C.toHull D.toHull)
    (h : LocalDense r B D) : LocalDense r A C := by
  have he := eventual_inter_eq S isOpen_Ioo hAB hCD
  intro V hV hn hs
  obtain ⟨x,hx,hxd⟩ := h V hV hn hs
  have hmem : x∈eventual S B.toHull.1 D.toHull.1∩Ioo (-r) r := ⟨hxd,hs hx⟩
  rw [← he] at hmem
  exact ⟨x,hx,hmem.1⟩

/-- A small exact dense self-shift generates arbitrary integer multiples
within the usable window. The radius loses only the displacement budget,
not one fresh collar at each induction step. -/
theorem dense_nat_multiples {T : LocalHull S} {r R t : ℝ}
    (ht : 0≤t) (h : LocalDense R T (tr t T)) :
    ∀ k : ℕ, r+(k:ℝ)*t≤R → LocalDense r T (tr ((k:ℝ)*t) T) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Nat.cast_zero,zero_mul]
    change LocalDense r T (PeriodicPartnerLocalTopology.translate S 0 T)
    rw [PeriodicPartnerLocalTopology.translate_zero]
    intro V hV hn hs
    obtain ⟨x,hx⟩ := hn
    obtain ⟨p,hp,hpx⟩ := T.toHull.2.1 x
    have hu : PeriodicPartnerEventualCoincidence.level S T.toHull.1 T.toHull.1 0=univ := by
      ext y
      obtain ⟨q,hq,_⟩ := T.toHull.2.1 y
      simp only [PeriodicPartnerEventualCoincidence.level,mem_ofPred_eq,iterate_zero,id,pow_zero,one_mul,mem_univ]
      exact ⟨fun _ => trivial,fun _ => ⟨q,hq.1,hq.1,hq.2⟩⟩
    exact ⟨x,hx,mem_iUnion.mpr ⟨0,by rw [hu,interior_univ]; trivial⟩⟩
  | succ k ih =>
    intro hk
    have hkt : r+(k:ℝ)*t≤R := by rw [Nat.cast_succ,add_mul,one_mul] at hk; linarith
    have hkpos : 0≤(k:ℝ)*t := mul_nonneg (Nat.cast_nonneg _) ht
    have hshift := localDense_shrink_shift h ((k:ℝ)*t) r (by rwa [abs_of_nonneg hkpos])
    rw [PeriodicPartnerLocalTopology.translate_translate,show (k:ℝ)*t+t=((k+1:ℕ):ℝ)*t by push_cast; ring] at hshift
    exact localDense_trans (ih hkt) hshift

theorem dense_int_multiples {T : LocalHull S} {r R t : ℝ}
    (ht : 0<t) (h : LocalDense R T (tr t T)) (k : ℤ)
    (hk : r+2*|(k:ℝ)*t|≤R) :
    LocalDense r T (tr ((k:ℝ)*t) T) := by
  by_cases hpos : 0≤k
  · let j := k.toNat
    have hj : (j:ℤ)=k := Int.toNat_of_nonneg hpos
    have hj' : (j:ℝ)=(k:ℝ) := by exact_mod_cast hj
    have hmul : 0≤(k:ℝ)*t := mul_nonneg (by exact_mod_cast hpos) ht.le
    rw [abs_of_nonneg hmul] at hk
    rw [← hj']
    exact dense_nat_multiples ht.le h j (by rw [hj']; linarith)
  · let j := (-k).toNat
    have hj : (j:ℤ)=-k := Int.toNat_of_nonneg (by omega)
    have hj' : (j:ℝ)=-(k:ℝ) := by exact_mod_cast hj
    have hmul : (k:ℝ)*t≤0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_lt (lt_of_not_ge hpos))) ht.le
    have hpos' := dense_nat_multiples ht.le h (r:=r+|(k:ℝ)*t|) j (by
      rw [hj',neg_mul,abs_of_nonpos hmul] at *; linarith)
    have hsh := localDense_shrink_shift (localDense_symm hpos') ((k:ℝ)*t) r le_rfl
    rw [PeriodicPartnerLocalTopology.translate_translate,hj',neg_mul,add_neg_cancel,
      PeriodicPartnerLocalTopology.translate_zero] at hsh
    exact hsh

theorem localDense_inflate {A B : LocalHull S} {r : ℝ}
    (h : LocalDense r A B) (n : ℕ) :
    LocalDense (S.β^n*r) ⟨inflateH^[n] A.toHull⟩ ⟨inflateH^[n] B.toHull⟩ := by
  intro V hV hn hsub
  let f := Homeomorph.mulLeft₀ (S.β^n) (pow_ne_zero _ S.β_pos.ne')
  have hpre : f ⁻¹' V ⊆ Ioo (-r) r := by
    intro x hx
    have hh := hsub hx
    change -(S.β^n*r)<S.β^n*x ∧ S.β^n*x<S.β^n*r at hh
    have hpos := pow_pos S.β_pos n
    rw [← mul_neg] at hh
    constructor
    · by_contra! hn
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hn hpos.le)) hh.1
    · by_contra! hn
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hn hpos.le)) hh.2
  have hne : (f ⁻¹' V).Nonempty := by
    obtain ⟨y,hy⟩ := hn
    exact ⟨f.symm y,by change f (f.symm y)∈V; simpa using hy⟩
  obtain ⟨x,hx,hxe⟩ := h _ (hV.preimage f.continuous) hne hpre
  exact ⟨f x,hx,local_eventual_inflate n hxe⟩

/-- Arbitrarily small local dense periods at one tiling supply arbitrarily
accurate dense periods of bounded size on arbitrarily large inflated
windows, with an explicit displacement budget. -/
theorem dense_periods_at_scale (hβ : 1<S.β) {T : LocalHull S} {ε : ℝ} (hε : 0<ε)
    (hsmall : ∀ δ>0, ∃ t : ℝ, 0 < |t| ∧ |t|<δ ∧ LocalDense ε T (tr t T))
    (L : ℝ) (hL : 0<L) :
    ∃ Q : LocalHull S, ∀ v : ℝ, |v|<L → ∀ δ>0,
      ∃ w : ℝ, |w-v|<δ ∧ LocalDense L Q (tr w Q) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (6*L/(ε/2)) hβ
  have hpos : 0<S.β^n := pow_pos S.β_pos n
  have hbig : 6*L<S.β^n*(ε/2) := (div_lt_iff₀ (half_pos hε)).mp hn
  let Q : LocalHull S := ⟨inflateH^[n] T.toHull⟩
  refine ⟨Q,fun v hv δ hδ => ?_⟩
  let d := min (ε/2) (min (L/S.β^n) (δ/S.β^n))
  have hd : 0<d := lt_min (half_pos hε) (lt_min (div_pos hL hpos) (div_pos hδ hpos))
  obtain ⟨t,ht,htd,htdens⟩ := hsmall d hd
  have hte : |t|<ε/2 := htd.trans_le (min_le_left _ _)
  have hposdens : LocalDense (ε/2) T (tr (|t|) T) := by
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0]
      exact localDense_mono (by linarith) htdens
    · rw [abs_of_nonpos ht0]
      have hh := localDense_shrink_shift (localDense_symm htdens) (-t) (ε/2) (by rw [abs_neg]; linarith)
      change LocalDense (ε/2) (PeriodicPartnerLocalTopology.translate S (-t) (PeriodicPartnerLocalTopology.translate S t T))
        (PeriodicPartnerLocalTopology.translate S (-t) T) at hh
      rw [PeriodicPartnerLocalTopology.translate_translate,neg_add_cancel,PeriodicPartnerLocalTopology.translate_zero] at hh
      exact hh
  let u := S.β^n*|t|
  have hu : 0<u := mul_pos hpos ht
  have huL : u<L := by
    have hh := htd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h' := (lt_div_iff₀ hpos).mp hh
    simpa [u,mul_comm] using h'
  have huδ : u<δ := by
    have hh := htd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h' := (lt_div_iff₀ hpos).mp hh
    simpa [u,mul_comm] using h'
  have hdense := localDense_inflate hposdens n
  have htr : (⟨inflateH^[n] (tr (|t|) T).toHull⟩ : LocalHull S)=tr u Q := by
    apply LocalHull.ext
    exact Psc.PeriodicPartnerProximal.inflateH_iterate_translate S T.toHull (|t|) n
  rw [htr] at hdense
  let k : ℤ := ⌊v/u⌋
  let w := (k:ℝ)*u
  have h1 : (k:ℝ)≤v/u := Int.floor_le _
  have h2 : v/u<(k:ℝ)+1 := Int.lt_floor_add_one _
  have hw1 : w≤v := (le_div_iff₀ hu).mp h1
  have hw2 : v<w+u := by have hh := (div_lt_iff₀ hu).mp h2; dsimp [w]; nlinarith
  have hwv : |w-v|<u := by rw [abs_of_nonpos (sub_nonpos.mpr hw1)]; linarith
  have hwL : |w|<2*L := by
    have hh := abs_add_le (w-v) v
    rw [sub_add_cancel] at hh
    linarith
  refine ⟨w,hwv.trans huδ,?_⟩
  exact dense_int_multiples hu hdense k (by linarith)

end Psc.C4LocalDensePeriods
