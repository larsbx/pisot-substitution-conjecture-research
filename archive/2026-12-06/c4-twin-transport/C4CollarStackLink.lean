import C4StackSubstitution
import H4CollarHull

namespace Psc.C4CollarStackLink
open Function Set Filter Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.PeriodicPartnerLocalRealization Psc.PeriodicPartnerEventualCoincidence
open Psc.C4StackRelation Psc.H4CollarHull
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

/-- Project the actual closed equivalence to the H4 collar graph.
The projected link need not be transitive; the local stack relation
will require taking its equivalence closure. -/
def CollarLink (ε : ℝ) (x y : Collar S ε) : Prop :=
  ∃ A B : LocalHull S, StackRel P hR A B ∧ project S ε A=x ∧ project S ε B=y

theorem collarLink_closed (hβ : 1<S.β) (ε : ℝ) :
    IsClosed {z : Collar S ε × Collar S ε | CollarLink P hR ε z.1 z.2} := by
  let : CompactSpace (LocalHull S) := Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  let E : Set (LocalHull S × LocalHull S) := {z | StackRel P hR z.1 z.2}
  let f : LocalHull S × LocalHull S → Collar S ε × Collar S ε :=
    fun z => (project S ε z.1,project S ε z.2)
  have hc : Continuous f := ((project_continuous S ε).comp continuous_fst).prodMk
    ((project_continuous S ε).comp continuous_snd)
  have hE : IsCompact E := (stack_closed P hR hβ).isCompact
  have he : {z : Collar S ε × Collar S ε | CollarLink P hR ε z.1 z.2}=f '' E := by
    ext z
    constructor
    · rintro ⟨A,B,h,ha,hb⟩
      exact ⟨(A,B),h,Prod.ext ha hb⟩
    · rintro ⟨⟨A,B⟩,h,he⟩
      exact ⟨A,B,h,congrArg Prod.fst he,congrArg Prod.snd he⟩
  rw [he]
  exact (hE.image hc).isClosed

theorem collarLink_symm (ε : ℝ) {x y : Collar S ε} (h : CollarLink P hR ε x y) :
    CollarLink P hR ε y x := by
  obtain ⟨A,B,h,ha,hb⟩ := h
  exact ⟨B,A,(stack_equivalence P hR).symm h,hb,ha⟩

/-- Local density is tested on every nonempty open subwindow of the
actual collar, rather than replacing it by an all-points condition. -/
def LocalDense (ε : ℝ) (A B : LocalHull S) : Prop :=
  ∀ V : Set ℝ, IsOpen V → V.Nonempty → V⊆Ioo (-ε) ε →
    (V ∩ eventual S A.toHull.1 B.toHull.1).Nonempty

theorem localDense_symm {ε : ℝ} {A B : LocalHull S}
    (h : LocalDense ε A B) : LocalDense ε B A := by
  intro V hV hne hsub
  rw [eventual_symm S B.toHull.1 A.toHull.1]
  exact h V hV hne hsub

theorem localDense_trans {ε : ℝ} {A B C : LocalHull S}
    (h1 : LocalDense ε A B) (h2 : LocalDense ε B C) : LocalDense ε A C := by
  intro V hV hne hsub
  obtain ⟨x,hx,he⟩ := h2 (V∩eventual S A.toHull.1 B.toHull.1)
    (hV.inter (eventual_open S _ _)) (h1 V hV hne hsub) (fun _ h => hsub h.1)
  exact ⟨x,hx.1,eventual_trans S B.toHull.2.1 hx.2 he⟩

include P hR in
theorem localDense_of_agree {ε : ℝ} {A B : LocalHull S}
    (h : Agree ε A.toHull B.toHull) : LocalDense ε A B := by
  have he := eventual_inter_eq S isOpen_Ioo (Agree.refl ε A.toHull) h
  have hd := (stack_reflexive P hR A).2
  intro V hV hne hsub
  obtain ⟨x,hx,hex⟩ := hd.inter_open_nonempty V hV hne
  have hmem : x∈eventual S A.toHull.1 A.toHull.1∩Ioo (-ε) ε := ⟨hex,hsub hx⟩
  rw [he] at hmem
  exact ⟨x,hx,hmem.1⟩

/-- Every projected link entails dense eventual agreement in the whole
collar between ANY representatives of its endpoints. -/
theorem localDense_of_link {ε : ℝ} {A B : LocalHull S}
    (h : CollarLink P hR ε (project S ε A) (project S ε B)) :
    LocalDense ε A B := by
  obtain ⟨C,D,hCD,hC,hD⟩ := h
  have hAC := project_eq_iff.mp hC.symm
  have hBD := project_eq_iff.mp hD
  have he := eventual_inter_eq S isOpen_Ioo hAC hBD.symm
  intro V hV hne hsub
  obtain ⟨x,hx,hex⟩ := hCD.2.inter_open_nonempty V hV hne
  have hm : x∈eventual S C.toHull.1 D.toHull.1∩Ioo (-ε) ε := ⟨hex,hsub hx⟩
  rw [← he] at hm
  exact ⟨x,hx,hm.1⟩

/-- The actual H4 collar projection supplies the local-density half
of the transitive-stack argument, uniformly for every finite chain.
No bound on component sizes or graph-spectrum assertion is made. -/
theorem localDense_of_chain {ε : ℝ} {x y : Collar S ε}
    (h : Relation.EqvGen (CollarLink P hR ε) x y) :
    ∀ A B : LocalHull S, project S ε A=x → project S ε B=y → LocalDense ε A B := by
  induction h with
  | rel x y h =>
    intro A B ha hb
    exact localDense_of_link P hR (ha.symm ▸ hb.symm ▸ h)
  | refl x =>
    intro A B ha hb
    exact localDense_of_agree P hR (project_eq_iff.mp (ha.trans hb.symm))
  | symm x y h ih =>
    intro A B ha hb
    exact localDense_symm (ih B A hb ha)
  | trans x y z h1 h2 ih1 ih2 =>
    intro A B ha hb
    obtain ⟨C,hC⟩ := project_surjective S ε y
    exact localDense_trans (ih1 A C ha hC) (ih2 C B hC hb)

theorem collarLink_inflate (hβ : 1<S.β) {ε : ℝ} (hε : 0≤ε) {x y : Collar S ε}
    (h : CollarLink P hR ε x y) :
    CollarLink P hR ε (bond S hε hβ.le x) (bond S hε hβ.le y) := by
  obtain ⟨A,B,h,ha,hb⟩ := h
  exact ⟨PeriodicPartnerLocalTopology.inflate S A,PeriodicPartnerLocalTopology.inflate S B,
    (stack_inflate_iff P hR A B).mpr h,
    (bond_project S hε hβ.le A).symm.trans (congrArg (bond S hε hβ.le) ha),
    (bond_project S hε hβ.le B).symm.trans (congrArg (bond S hε hβ.le) hb)⟩

end Psc.C4CollarStackLink
