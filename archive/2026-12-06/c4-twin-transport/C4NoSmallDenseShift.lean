import C4LocalDensePeriods

namespace Psc.C4NoSmallDenseShift
open Function Set Filter Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.PeriodicPartnerEventualCoincidence Psc.C4CollarStackLink Psc.C4CollarChainBound
open Psc.C4LocalDensePeriods Psc.C4RankTwoAnchor Psc.C4PartnerTransport Psc.C4ClosedFibre
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

/-- Primitivity gives one uniform bound on the displacement needed to find
a prescribed *exact* finite window in any tiling. The patch chart shifts
are corrected, rather than treating approximate ordinary agreement as
literal tile equality. -/
theorem bounded_window_occurs (hβ : 1<S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e) (U : LocalHull S) (R : ℝ) :
    ∃ B>0, ∀ Q : LocalHull S, ∃ t : ℝ, |t|<B ∧ Agree R U.toHull (tr t Q).toHull := by
  classical
  let : CompactSpace (LocalHull S) := Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  obtain ⟨n,hn⟩ := exists_nat_gt R
  let V (t : ℝ) : Set (LocalHull S) := (tr t) ⁻¹' patch S U 1 n
  have hV (t : ℝ) : IsOpen (V t) := (isOpen_patch S U 1 n).preimage (translateHomeomorph S t).continuous_toFun
  have hcover : (univ : Set (LocalHull S))⊆⋃ t,V t := by
    intro Q _
    have hden := dense_translate hβ hprim Q
    obtain ⟨t,ht⟩ := hden.exists_mem_open (isOpen_patch S U 1 n) ⟨U,mem_patch_self U zero_lt_one n⟩
    exact mem_iUnion.mpr ⟨t,ht⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V hV hcover
  let B : ℝ := (∑ t ∈ s, |t|)+2
  have hsum : 0≤∑ t ∈ s, |t| := Finset.sum_nonneg (fun t _ => abs_nonneg t)
  refine ⟨B,by dsimp [B]; linarith,fun Q => ?_⟩
  obtain ⟨t,ht⟩ := mem_iUnion.mp (hs (mem_univ Q))
  obtain ⟨hts,htv⟩ := mem_iUnion.mp ht
  obtain ⟨r,hr,hag⟩ := htv
  have htr : |t|≤∑ u ∈ s, |u| := Finset.single_le_sum (fun u _ => abs_nonneg u) hts
  refine ⟨-r+t,?_ ,?_⟩
  · have hh := abs_add_le (-r) t
    rw [abs_neg] at hh
    dsimp [B]
    linarith
  · change Agree (n:ℝ) U.toHull (LengthSubst.translate (-r) (LengthSubst.translate t Q.toHull)) at hag
    rw [LengthSubst.translate_translate] at hag
    exact agree_mono hag hn.le

/-- One common literal window of the two regional approximants suffices;
full regional proximality is not assumed or silently inferred from
equality of their geometric fibre. -/
def ExactBridge (A B : LocalHull S) : Prop :=
  ∃ X Y : LocalHull S, ∃ v : ℝ,
    Agree 1 A.toHull X.toHull ∧ Agree 1 B.toHull Y.toHull ∧
    Agree 1 (tr v X).toHull (tr v Y).toHull

/-- If every small nonzero self-shift is excluded from being necessary,
a single exact regional bridge for a forward-disjoint pair rules out
arbitrarily small dense self-shifts anywhere. This is the geometric core
of the one-dimensional no-almost-automorphic argument. -/
theorem noSmallDenseShift_of_exactBridge (hβ : 1<S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
    {A B : LocalHull S} (hstable : StableRel P hR A B)
    (hbridge : ExactBridge A B) {ε : ℝ} (hε : 0<ε) :
    NoSmallDenseShift S ε := by
  obtain ⟨X,Y,v,hAX,hBY,hXY⟩ := hbridge
  let R := |v|+2
  obtain ⟨K,hK,hX⟩ := bounded_window_occurs hβ hprim X R
  obtain ⟨M,hM,hY⟩ := bounded_window_occurs hβ hprim Y R
  let L := K+M+|v|+3
  have hL : 0<L := by dsimp [L]; linarith [abs_nonneg v]
  intro T
  by_contra! hn
  have hsmall : ∀ δ>0, ∃ t : ℝ, 0 < |t| ∧ |t|<δ ∧ LocalDense ε T (tr t T) := by
    intro δ hδ
    obtain ⟨t,ht,hd,hne⟩ := hn δ hδ
    exact ⟨t,abs_pos.mpr hne,ht,hd⟩
  obtain ⟨Q,hperiod⟩ := dense_periods_at_scale hβ hε hsmall L hL
  obtain ⟨a,ha,hXa⟩ := hX Q
  obtain ⟨b,hb,hYb⟩ := hY Q
  obtain ⟨w,hw,hD⟩ := hperiod v (by dsimp [L]; linarith) (1/2) (by norm_num)
  have hW : |w|≤|v|+1/2 := by
    have hh := abs_add_le (w-v) v
    rw [sub_add_cancel] at hh
    linarith
  have hperiodA := localDense_shrink_shift hD a (1/2) (by dsimp [L]; linarith [abs_nonneg v])
  have hperiodB := localDense_shrink_shift hD b (1/2) (by dsimp [L]; linarith [abs_nonneg v])
  rw [PeriodicPartnerLocalTopology.translate_translate] at hperiodA hperiodB
  have hshiftX := agree_translate_of_agree w (agree_mono hXa (show 1/2+|w|≤R from by dsimp [R]; linarith))
  have hshiftY := agree_translate_of_agree w (agree_mono hYb (show 1/2+|w|≤R from by dsimp [R]; linarith))
  change Agree (1/2) (LengthSubst.translate w X.toHull)
    (LengthSubst.translate w (LengthSubst.translate a Q.toHull)) at hshiftX
  change Agree (1/2) (LengthSubst.translate w Y.toHull)
    (LengthSubst.translate w (LengthSubst.translate b Q.toHull)) at hshiftY
  rw [LengthSubst.translate_translate,add_comm w a] at hshiftX
  rw [LengthSubst.translate_translate,add_comm w b] at hshiftY
  have hcommon := agree_translate_of_agree (w-v)
    (agree_mono hXY (show 1/2+|w-v|≤1 from by linarith))
  change Agree (1/2) (LengthSubst.translate (w-v) (LengthSubst.translate v X.toHull))
    (LengthSubst.translate (w-v) (LengthSubst.translate v Y.toHull)) at hcommon
  rw [LengthSubst.translate_translate,LengthSubst.translate_translate,sub_add_cancel] at hcommon
  have hmid : Agree (1/2) (tr (a+w) Q).toHull (tr (b+w) Q).toHull :=
    hshiftX.symm.trans (hcommon.trans hshiftY)
  have hdenseMid := localDense_of_agree P hR hmid
  have hdensePQ := localDense_trans hperiodA (localDense_trans hdenseMid (localDense_symm hperiodB))
  have hA : Agree (1/2) A.toHull (tr a Q).toHull :=
    (agree_mono hAX (by norm_num)).trans (agree_mono hXa (by dsimp [R]; linarith [abs_nonneg v]))
  have hB : Agree (1/2) B.toHull (tr b Q).toHull :=
    (agree_mono hBY (by norm_num)).trans (agree_mono hYb (by dsimp [R]; linarith [abs_nonneg v]))
  have hDAB := localDense_agree hA hB hdensePQ
  obtain ⟨x,_,hx⟩ := hDAB (Ioo (-(1/2:ℝ)) (1/2)) isOpen_Ioo
    ⟨0,by norm_num⟩ (fun _ h => h)
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  obtain ⟨p,hp,hq,hsupp⟩ := interior_subset hn
  have hrel := (hstable n).2
  change ∀ p, p∈(((PeriodicPartnerLocalTopology.inflate S)^[n] A).toHull).1 →
    p∉(((PeriodicPartnerLocalTopology.inflate S)^[n] B).toHull).1 at hrel
  have hval (T : S.Hull) (n : ℕ) : (inflateH^[n] T).1=S.inflate^[n] T.1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply']; exact congrArg S.inflate ih
  rw [toHull_iterate,toHull_iterate,hval,hval] at hrel
  exact hrel p hp hq

end Psc.C4NoSmallDenseShift
