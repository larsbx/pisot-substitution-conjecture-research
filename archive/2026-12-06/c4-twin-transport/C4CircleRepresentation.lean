import C4CircleNaturality
import Mathlib.Topology.PartitionOfUnity

namespace Psc.C4CircleRepresentation
open Function Set Filter Topology
open scoped BigOperators
open Psc.H4Cech Psc.H4Cech.Cover
open Psc.C4CircleCharts Psc.C4CircleCocycle Psc.C4CircleClass Psc.C4CircleNaturality
variable {X : Type*} [TopologicalSpace X]

/-- A single nonzero integer clears all finite nerve coefficients. -/
theorem clear_finite_denominators {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, ∃ k : ℤ, (m:ℚ)*q i = (k:ℚ) := by
  classical
  let m := ∏ i, (q i).den
  refine ⟨m,Finset.prod_pos (fun i _ => (q i).pos),?_⟩
  intro i
  obtain ⟨d,hd⟩ : (q i).den ∣ m :=
    Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  refine ⟨(d:ℤ)*(q i).num,?_⟩
  have hq : q i = ((q i).num:ℚ)/((q i).den:ℚ) := (Rat.num_div_den _).symm
  have hden : ((q i).den:ℚ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
  conv_lhs => rw [hq]
  rw [hd]
  simp only [Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  field_simp

/-- Local primitives obtained from a subordinate partition of unity. -/
noncomputable def primitive (U : Cover X) (c : U.Z1)
    (w : PartitionOfUnity (Fin U.n) X univ) (i : Fin U.n) (x : X) : ℝ :=
  ∑ k, w k x * (c.val k i : ℝ)

theorem primitive_continuous (U : Cover X) (c : U.Z1)
    (w : PartitionOfUnity (Fin U.n) X univ) (i : Fin U.n) :
    Continuous (primitive U c w i) :=
  continuous_finsetSum _ (fun k _ => (w k).continuous.mul continuous_const)

theorem primitive_difference (U : Cover X) (c : U.Z1)
    (w : PartitionOfUnity (Fin U.n) X univ) (hw : w.IsSubordinate U.sets)
    (i j : Fin U.n) (x : X) (hi : x ∈ U.sets i) (hj : x ∈ U.sets j) :
    primitive U c w j x - primitive U c w i x = (c.val i j : ℝ) := by
  unfold primitive
  rw [← Finset.sum_sub_distrib]
  have hsum : ∑ k, w k x = 1 := w.sum_finsupport' (mem_univ x) (Finset.subset_univ _)
  calc
    _ = ∑ k, w k x * (c.val i j : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : w k x = 0
      · simp [hk]
      · have hmem : x ∈ U.sets k := hw k (subset_closure (show x ∈ Function.support (w k) from hk))
        have ht := congrArg (fun a : ℚ => (a:ℝ)) (triple c k i j x hmem hi hj)
        push_cast at ht
        rw [← mul_sub]
        congr 1
        linarith
    _ = _ := by rw [← Finset.sum_mul,hsum,one_mul]

/-- An integral nerve cocycle gives a continuous circle function by gluing
the actual local real primitives modulo one. -/
theorem exists_circle_primitive [CompactSpace X] [T2Space X]
    (U : Cover X) (c : U.Z1) (hc : ∀ i j, ∃ k : ℤ, c.val i j = (k:ℚ)) :
    ∃ (z : C(X,PhaseCircle)) (l : Fin U.n → X → ℝ),
      (∀ i, Continuous (l i)) ∧
      (∀ i x, x ∈ U.sets i → (l i x : PhaseCircle) = z x) ∧
      ∀ i j x, x ∈ U.sets i → x ∈ U.sets j → l j x - l i x = (c.val i j:ℝ) := by
  classical
  obtain ⟨w,hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U.sets U.isOpen
    (fun x _ => mem_iUnion.mpr (U.covers x))
  let l := primitive U c w
  let idx (x : X) := (U.covers x).choose
  have hi (x : X) : x ∈ U.sets (idx x) := (U.covers x).choose_spec
  have hd := primitive_difference U c w hw
  let z : X → PhaseCircle := fun x => (l (idx x) x : PhaseCircle)
  have hp (i : Fin U.n) (x : X) (hx : x ∈ U.sets i) : (l i x : PhaseCircle) = z x := by
    have he := hd (idx x) i x (hi x) hx
    obtain ⟨k,hk⟩ := hc (idx x) i
    rw [hk,Rat.cast_intCast] at he
    have hz : ((l i x - l (idx x) x : ℝ):PhaseCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨k,by simpa [zsmul_eq_mul] using he.symm⟩
    rw [AddCircle.coe_sub,sub_eq_zero] at hz
    exact hz
  have hz : Continuous z := by
    rw [continuous_iff_continuousAt]
    intro x
    have hcont := ((AddCircle.continuous_mk' (1:ℝ)).comp
      (primitive_continuous U c w (idx x))).continuousAt (x:=x)
    apply hcont.congr
    filter_upwards [(U.isOpen (idx x)).mem_nhds (hi x)] with y hy
    exact hp (idx x) y hy
  exact ⟨⟨z,hz⟩,l,primitive_continuous U c w,hp,hd⟩

/-- Shrink a finite indexed cover with globally continuous local lifts to
a finite cover on which every lift has small oscillation. -/
theorem narrow_refinement [CompactSpace X] (U : Cover X)
    (z : C(X,PhaseCircle)) (l : Fin U.n → X → ℝ)
    (hl : ∀ i, Continuous (l i))
    (hp : ∀ i x, x ∈ U.sets i → (l i x : PhaseCircle) = z x) :
    ∃ (D : LiftData z (1/4:ℝ)) (r : Over U D.cover id),
      ∀ i x, D.lift i x = l (r.index i) x := by
  classical
  let idx (x : X) := (U.covers x).choose
  have hi (x : X) : x ∈ U.sets (idx x) := (U.covers x).choose_spec
  let V (x : X) := U.sets (idx x) ∩ (l (idx x)) ⁻¹' Ioo (l (idx x) x-1/16) (l (idx x) x+1/16)
  have hv (x : X) : IsOpen (V x) := (U.isOpen _).inter (isOpen_Ioo.preimage (hl _))
  have hx (x : X) : x ∈ V x := ⟨hi x,by change l (idx x) x-1/16 < l (idx x) x ∧ l (idx x) x < l (idx x) x+1/16; constructor <;> linarith⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V hv
    (show (univ:Set X) ⊆ ⋃ x, V x from fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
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
  let r : Over U C id := ⟨fun i => idx (e i).1,fun _ _ h => h.1⟩
  let D : LiftData z (1/4:ℝ) :=
    { cover := C
      lift := fun i => l (r.index i)
      cont := fun i => (hl _).continuousOn
      phase := fun i x h => hp _ x (r.maps i x h)
      osc := by
        intro i x y hx hy
        have h1 := hx.2
        have h2 := hy.2
        change l (idx (e i).1) x ∈ Ioo _ _ at h1
        change l (idx (e i).1) y ∈ Ioo _ _ at h2
        exact abs_lt.mpr ⟨by dsimp [r]; linarith [h1.1,h2.2],by dsimp [r]; linarith [h1.2,h2.1]⟩ }
  exact ⟨D,r,fun _ _ => rfl⟩

/-- The class of the glued circle map is literally the original integral
cocycle class, using a finite narrow refinement of its local primitives. -/
theorem integral_class_represented [CompactSpace X] [T2Space X]
    (U : Cover X) (c : U.Z1) (hc : ∀ i j, ∃ k : ℤ, c.val i j = (k:ℚ)) :
    ∃ z : C(X,PhaseCircle), phaseClass z = includeCover U (Submodule.Quotient.mk c) := by
  obtain ⟨z,l,hl,hp,hd⟩ := exists_circle_primitive U c hc
  obtain ⟨D,r,hD⟩ := narrow_refinement U z l hl hp
  have he : cocycle D (by norm_num) = pullZ1 r c := by
    apply Subtype.ext
    funext i j
    by_cases h : D.cover.overlap i j
    · obtain ⟨x,hi,hj⟩ := h
      have h1 := cocycle_real D (by norm_num) i j x hi hj
      rw [hD,hD,hd _ _ x (r.maps i x hi) (r.maps j x hj)] at h1
      have heq := Rat.cast_injective (α:=ℝ) h1
      change _ = D.cover.mask (fun i j => c.val (r.index i) (r.index j)) i j
      simpa [mask,show D.cover.overlap i j from ⟨x,hi,hj⟩] using heq
    · exact (off_overlap (cocycle D (by norm_num)) i j h).trans (off_overlap (pullZ1 r c) i j h).symm
  refine ⟨z,?_⟩
  rw [phaseClass_eq_liftClass D]
  unfold liftClass
  rw [he,← pullH1_mk r,include_refine]

/-- Every rational class has a strictly positive integer multiple
represented by a continuous circle map. -/
theorem rational_class_represented [CompactSpace X] [T2Space X] (a : CechH1 X) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : C(X,PhaseCircle), phaseClass z = (m:ℚ) • a := by
  obtain ⟨U,b,rfl⟩ := Module.DirectLimit.exists_of a
  obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨m,hm,hint⟩ := clear_finite_denominators (fun p : Fin U.n × Fin U.n => c.val p.1 p.2)
  obtain ⟨z,hz⟩ := integral_class_represented U ((m:ℚ) • c) (fun i j => hint (i,j))
  refine ⟨m,hm,z,?_⟩
  rw [hz,← map_smul]
  congr 1
end Psc.C4CircleRepresentation
