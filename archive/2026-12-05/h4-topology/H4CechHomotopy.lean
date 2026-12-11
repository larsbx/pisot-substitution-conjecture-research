/- Degree-one Čech homotopy invariance from the actual finite-cover model.
   The pullbacks of a class are locally constant in the homotopy parameter. -/
import H4CechContinuity

set_option autoImplicit false

namespace Psc.H4Cech
open Function Set Topology Module Cover

variable {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

theorem continuous_slice (H : T × X → Y) (hH : Continuous H) (t : T) :
    Continuous (fun x => H (t,x)) := hH.comp (continuous_const.prodMk continuous_id)

variable [CompactSpace X]

/-- For every represented class, a finite subcover of the domain lets the
same refinement witness work in a whole neighbourhood of the parameter. -/
theorem pullback_locally_constant (H : T × X → Y) (hH : Continuous H)
    (U : Cover Y) (a : U.H1) (t : T) :
    ∃ W : Set T, IsOpen W ∧ t ∈ W ∧ ∀ s ∈ W,
      pullCech (fun x => H (s,x)) (continuous_slice H hH s) (includeCover U a) =
      pullCech (fun x => H (t,x)) (continuous_slice H hH t) (includeCover U a) := by
  classical
  choose i hi using fun x : X => U.covers (H (t,x))
  have hlocal (x : X) : ∃ (W : Set T) (V : Set X), IsOpen W ∧ IsOpen V ∧
      t ∈ W ∧ x ∈ V ∧ W ×ˢ V ⊆ H ⁻¹' U.sets (i x) :=
    isOpen_prod_iff.mp ((U.isOpen (i x)).preimage hH) t x (hi x)
  choose W V hW hV ht hx hsub using hlocal
  obtain ⟨J,hJ⟩ := finite_cover_nhds (fun x => (hV x).mem_nhds (hx x))
  let Wt : Set T := ⋂ j ∈ J, W j
  let j := (Fintype.equivFin ↥J).symm
  let C : Cover X :=
    { n := Fintype.card ↥J
      sets := fun k => V (j k).1
      isOpen := fun k => hV (j k).1
      covers := fun x => by
        have hh := Set.eq_univ_iff_forall.mp hJ x
        obtain ⟨z,hz,hzx⟩ := Set.mem_iUnion₂.mp hh
        exact ⟨j.symm ⟨z,hz⟩,by simpa only [Equiv.apply_symm_apply] using hzx⟩ }
  let r (s : T) (hs : s ∈ Wt) : Over U C (fun x => H (s,x)) :=
    ⟨fun k => i (j k).1,fun k x h =>
      hsub (j k).1 ⟨Set.mem_iInter₂.mp hs _ (j k).2,h⟩⟩
  have ht' : t ∈ Wt := Set.mem_iInter₂.mpr fun k _ => ht k
  refine ⟨Wt,isOpen_biInter_finset (fun z _ => hW z),ht',fun s hs => ?_⟩
  rw [pullCech_refined (continuous_slice H hH s) (r s hs),
    pullCech_refined (continuous_slice H hH t) (r t ht')]
  rw [pullH1_sameIndex (r s hs) (r t ht') rfl]

/-- Homotopic maps from a compact space induce the same rational Čech H¹
map. A preconnected parameter space is enough; the interval is the usual case. -/
theorem pullCech_homotopy [PreconnectedSpace T] (H : T × X → Y) (hH : Continuous H)
    (t s : T) : pullCech (fun x => H (s,x)) (continuous_slice H hH s) =
      pullCech (fun x => H (t,x)) (continuous_slice H hH t) := by
  apply LinearMap.ext
  intro z
  obtain ⟨U,a,rfl⟩ := Module.DirectLimit.exists_of z
  let f (s : T) := pullCech (fun x => H (s,x)) (continuous_slice H hH s) (includeCover U a)
  let E : Set T := {s | f s = f t}
  have ho : IsOpen E := isOpen_iff_forall_mem_open.mpr fun r hr => by
    obtain ⟨W,hW,hrW,he⟩ := pullback_locally_constant H hH U a r
    exact ⟨W,fun w hw => (he w hw).trans hr,hW,hrW⟩
  have hc : IsClosed E := isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun r hr => by
    obtain ⟨W,hW,hrW,he⟩ := pullback_locally_constant H hH U a r
    exact ⟨W,fun w hw hEq => hr ((he w hw).symm.trans hEq),hW,hrW⟩)
  have he : E = univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨t,rfl⟩
  exact (Set.eq_univ_iff_forall.mp he) s

end Psc.H4Cech
