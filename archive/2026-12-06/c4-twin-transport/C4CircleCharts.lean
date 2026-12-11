import C4ActualEigenphases
import H4CechDegreeOne

namespace Psc.C4CircleCharts
open Function Set Filter Topology
open Psc.H4Cech Psc.H4Cech.Cover
abbrev PhaseCircle := AddCircle (1:ℝ)
variable {X : Type*} [TopologicalSpace X]

/-- Finite open-cover data of genuine local real lifts with a uniform
oscillation bound. The bound is in real coordinates, not modulo one. -/
structure LiftData (z : C(X,PhaseCircle)) (b : ℝ) where
  cover : Cover X
  lift : Fin cover.n → X → ℝ
  cont : ∀ i, ContinuousOn (lift i) (cover.sets i)
  phase : ∀ i x, x ∈ cover.sets i → (lift i x : PhaseCircle) = z x
  osc : ∀ i x y, x ∈ cover.sets i → y ∈ cover.sets i → |lift i x-lift i y| < b

/-- Local real chart with arbitrarily small diameter around any circle
point. It is the actual quotient chart, not a chosen discontinuous root. -/
theorem small_local_chart (z : PhaseCircle) :
    ∃ (U : Set PhaseCircle) (l : PhaseCircle → ℝ), IsOpen U ∧ z ∈ U ∧
      ContinuousOn l U ∧ (∀ y ∈ U, (l y : PhaseCircle)=y) ∧
      ∀ y w, y ∈ U → w ∈ U → |l y-l w| < (1/4:ℝ) := by
  let : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
  obtain ⟨r,hr⟩ : ∃ r : ℝ, (r : PhaseCircle)=z := QuotientAddGroup.mk_surjective z
  let U := ((↑) : ℝ → PhaseCircle) '' Ioo (r-1/16) (r+1/16)
  let l : PhaseCircle → ℝ := fun y => (AddCircle.equivIco (1:ℝ) (r-1/2) y).1
  have hU : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hbound (s : ℝ) (hs : s ∈ Ioo (r-1/16) (r+1/16)) :
      s ∈ Ico (r-1/2) (r-1/2+1) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hl (s : ℝ) (hs : s ∈ Ioo (r-1/16) (r+1/16)) : l (s:PhaseCircle) = s := by
    dsimp [l]
    rw [AddCircle.equivIco_coe_eq (hbound s hs)]
  refine ⟨U,l,hU,⟨r,⟨by linarith,by linarith⟩,hr⟩,?_,?_,?_⟩
  · rintro y ⟨s,hs,rfl⟩
    have hne : (s:PhaseCircle) ≠ ((r-1/2:ℝ):PhaseCircle) := by
      intro he
      have he' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hbound s hs)
        (show r-1/2 ∈ Ico (r-1/2) (r-1/2+1) from ⟨le_rfl,by linarith⟩)).mp he
      linarith [hs.1]
    exact (continuous_subtype_val.continuousAt.comp
      (AddCircle.continuousAt_equivIco (1:ℝ) (r-1/2) hne)).continuousWithinAt
  · intro y hy
    exact AddCircle.coe_equivIco
  · rintro y w ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
    rw [hl s hs,hl t ht]
    exact abs_lt.mpr ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩

/-- Compactness gives a finite indexed chart cover for any continuous
circle phase on the actual space. No cohomology comparison is presumed. -/
theorem exists_lift_data [CompactSpace X] (z : C(X,PhaseCircle)) :
    Nonempty (LiftData z (1/4:ℝ)) := by
  classical
  choose U l hU hz hc hp ho using fun x : X => small_local_chart (z x)
  let V (x : X) := z ⁻¹' U x
  have hv (x : X) : IsOpen (V x) := (hU x).preimage z.continuous
  have hcover : (univ:Set X) ⊆ ⋃ x, V x := by
    intro x hx
    exact mem_iUnion.mpr ⟨x,hz x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V hv hcover
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (by simp : Fintype.card s = s.card)).symm
  let C : Cover X :=
    { n := s.card
      sets := fun i => V (e i).1
      isOpen := fun i => hv (e i).1
      covers := by
        intro x
        obtain ⟨y,hy⟩ := mem_iUnion.mp (hs (mem_univ x))
        obtain ⟨hys,hxy⟩ := mem_iUnion.mp hy
        exact ⟨e.symm ⟨y,hys⟩,by simpa using hxy⟩ }
  refine ⟨⟨C,fun i x => l (e i).1 (z x),?_,?_,?_⟩⟩
  · intro i
    exact (hc (e i).1).comp z.continuous.continuousOn (fun x hx => hx)
  · intro i x hx
    exact hp (e i).1 _ hx
  · intro i x y hx hy
    exact ho (e i).1 _ _ hx hy

end Psc.C4CircleCharts
