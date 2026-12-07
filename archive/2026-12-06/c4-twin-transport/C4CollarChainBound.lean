import C4CollarStackLink

namespace Psc.C4CollarChainBound
open Function Set Filter Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst Psc.PeriodicPartnerLocalTopology
open Psc.PeriodicPartnerRealization Psc.PeriodicPartnerEventualCoincidence
open Psc.C4StackRelation Psc.C4CollarStackLink Psc.H4CollarHull
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

abbrev CollarChain (ε : ℝ) := Relation.EqvGen (CollarLink P hR ε)

/-- Exact local no-small-return condition. It is a separate mathematical
obligation, not a consequence of mere compactness of the fibre relation. -/
def NoSmallDenseShift (S : LengthSubst (Fin 3)) (ε : ℝ) : Prop :=
  ∀ T : LocalHull S, ∃ δ>0, ∀ t : ℝ, |t|<δ →
    LocalDense ε T (PeriodicPartnerLocalTopology.translate S t T) → t=0

theorem localDense_shrink_shift {ε : ℝ} {A B : LocalHull S}
    (h : LocalDense ε A B) (t r : ℝ) (hr : r+|t|≤ε) :
    LocalDense r (PeriodicPartnerLocalTopology.translate S t A)
      (PeriodicPartnerLocalTopology.translate S t B) := by
  intro V hV hne hsub
  let f := Homeomorph.addRight t
  have hV' : IsOpen (f '' V) := f.isOpenMap V hV
  have hs' : f '' V ⊆ Ioo (-ε) ε := by
    rintro _ ⟨x,hx,rfl⟩
    change x+t ∈ Ioo (-ε) ε
    have hx' := hsub hx
    exact ⟨by linarith [hx'.1,neg_abs_le t],by linarith [hx'.2,le_abs_self t]⟩
  obtain ⟨x,⟨y,hy,rfl⟩,he⟩ := h _ hV' (hne.image f) hs'
  refine ⟨y,hy,?_⟩
  change y ∈ eventual S (shift t A.toHull.1) (shift t B.toHull.1)
  rw [eventual_shift]
  exact he

/-- A sufficiently small flow box meets each projected chain component
in at most one collar point, provided the no-small-shift hypothesis
is available on a smaller window. -/
theorem flowbox_chain_unique {ε : ℝ} (hε : 0<ε)
    (hno : NoSmallDenseShift S (ε/2)) (T : LocalHull S) :
    ∃ U : Set (LocalHull S), IsOpen U ∧ T∈U ∧
      ∀ A B : LocalHull S, A∈U → B∈U →
        CollarChain P hR ε (project S ε A) (project S ε B) →
          project S ε A=project S ε B := by
  obtain ⟨δ,hδ,hδ'⟩ := hno T
  let d := min (δ/3) (min (ε/2) 1)
  have hd : 0<d := lt_min (by positivity) (lt_min (by positivity) zero_lt_one)
  obtain ⟨n,hn⟩ := exists_nat_gt (ε+1)
  refine ⟨patch S T d n,isOpen_patch S _ _ _,mem_patch_self T hd _,?_⟩
  intro A B ha hb hc
  obtain ⟨r,hr,hA⟩ := ha
  obtain ⟨s,hs,hB⟩ := hb
  have hr1 := hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs1 := hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hrε := hr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrδ := hr.trans_le (min_le_left _ _)
  have hsδ := hs.trans_le (min_le_left _ _)
  have hAr := agree_translate_of_agree r
    (agree_mono hA (show ε+|r|≤(n:ℝ) from by linarith))
  have hBs := agree_translate_of_agree s
    (agree_mono hB (show ε+|s|≤(n:ℝ) from by linarith))
  rw [LengthSubst.translate_translate,add_neg_cancel,LengthSubst.translate_zero] at hAr hBs
  have hAr' : project S ε (PeriodicPartnerLocalTopology.translate S r T)=project S ε A :=
    project_eq_iff.mpr hAr
  have hBs' : project S ε (PeriodicPartnerLocalTopology.translate S s T)=project S ε B :=
    project_eq_iff.mpr hBs
  have hdense := localDense_of_chain P hR hc _ _ hAr' hBs'
  have hsmall := localDense_shrink_shift hdense (-r) (ε/2) (by rw [abs_neg]; linarith)
  rw [PeriodicPartnerLocalTopology.translate_translate,PeriodicPartnerLocalTopology.translate_translate,neg_add_cancel,PeriodicPartnerLocalTopology.translate_zero] at hsmall
  have hsr : |-r+s|<δ := by
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp hrδ).1,(abs_lt.mp hrδ).2,
      (abs_lt.mp hsδ).1,(abs_lt.mp hsδ).2]
  have hsame := hδ' (-r+s) hsr hsmall
  have he : r=s := by linarith
  rw [he] at hAr'
  exact hAr'.symm.trans hBs'

/-- No-small dense shifts imply uniform finiteness of the local
transitive components by compactness: select one point per flow box. -/
theorem chain_components_finite (hε : 0<ε) (hno : NoSmallDenseShift S (ε/2)) :
    ∃ n : ℕ, ∀ x : Collar S ε, ∃ F : Finset (Collar S ε),
      F.card≤n ∧ ∀ y, CollarChain P hR ε x y ↔ y∈F := by
  classical
  let : CompactSpace (LocalHull S) := Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  choose U hU hT huniq using flowbox_chain_unique P hR hε hno
  have hcover : (univ : Set (LocalHull S)) ⊆ ⋃ T,U T :=
    fun T _ => mem_iUnion.mpr ⟨T,hT T⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  refine ⟨s.card,fun x => ?_⟩
  let E : Set (Collar S ε) := {y | CollarChain P hR ε x y}
  have hex (y : E) : ∃ T ∈ s, y.val ∈ project S ε '' U T := by
    obtain ⟨A,hA⟩ := project_surjective S ε y.val
    obtain ⟨T,hT⟩ := mem_iUnion.mp (hs (mem_univ A))
    obtain ⟨ht,ha⟩ := mem_iUnion.mp hT
    exact ⟨T,ht,A,ha,hA⟩
  choose k hk hkm using hex
  let f : E → ↥s := fun y => ⟨k y,hk y⟩
  have hinj : Injective f := by
    intro y z he
    have hke := congrArg Subtype.val he
    change k y = k z at hke
    obtain ⟨A,hA,hAy⟩ := hkm y
    obtain ⟨B,hB,hBz⟩ := hkm z
    rw [← hke] at hB
    have hchain : CollarChain P hR ε (project S ε A) (project S ε B) := by
      rw [hAy,hBz]
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ y.property) z.property
    exact Subtype.ext (hAy.symm.trans ((huniq (k y) A B hA hB hchain).trans hBz))
  let : Finite E := Finite.of_injective f hinj
  have hfinite : E.Finite := Set.toFinite E
  let := hfinite.fintype
  refine ⟨hfinite.toFinset,?_,fun y => (hfinite.mem_toFinset).symm⟩
  have hcard := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe,Set.Finite.card_toFinset] using hcard

end Psc.C4CollarChainBound
