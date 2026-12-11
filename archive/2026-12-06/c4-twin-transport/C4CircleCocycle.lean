import C4CircleCharts

namespace Psc.C4CircleCocycle
open Function Set Filter Topology
open Psc.H4Cech Psc.H4Cech.Cover
open Psc.C4CircleCharts

variable {X : Type*} [TopologicalSpace X]

/-- Two real representatives of one circle point differ by an integer. -/
theorem integral_difference {a b : ℝ} (h : (a:PhaseCircle)=(b:PhaseCircle)) :
    ∃ n : ℤ, a-b = (n:ℝ) := by
  have hz : ((a-b:ℝ):PhaseCircle)=0 := by rw [AddCircle.coe_sub,h,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (p:=(1:ℝ))).mp hz
  rw [zsmul_eq_mul,mul_one] at hn
  exact ⟨n,hn.symm⟩

/-- Two integer-valued differences at distance below one are equal. -/
theorem integer_difference_unique {a b : ℝ}
    (ha : ∃ n : ℤ, a = (n:ℝ)) (hb : ∃ n : ℤ, b = (n:ℝ))
    (h : |a-b|<1) : a=b := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  rw [hi,hj] at h ⊢
  have h0 : (-1:ℤ) < i-j := by exact_mod_cast (abs_lt.mp h).1
  have h1 : i-j < (1:ℤ) := by exact_mod_cast (abs_lt.mp h).2
  have he : i=j := by omega
  rw [he]

/-- A difference of real lifts is constant on the intersection even
when the intersection is disconnected, because the two oscillations
sum to at most one. -/
theorem difference_constant {z : C(X,PhaseCircle)} {b c : ℝ}
    (D : LiftData z b) (E : LiftData z c) (hbc : b+c≤1)
    (i : Fin D.cover.n) (j : Fin E.cover.n) (x y : X)
    (hxi : x ∈ D.cover.sets i) (hxj : x ∈ E.cover.sets j)
    (hyi : y ∈ D.cover.sets i) (hyj : y ∈ E.cover.sets j) :
    E.lift j x-D.lift i x=E.lift j y-D.lift i y := by
  apply integer_difference_unique
  · exact integral_difference ((E.phase j x hxj).trans (D.phase i x hxi).symm)
  · exact integral_difference ((E.phase j y hyj).trans (D.phase i y hyi).symm)
  have h1 := abs_lt.mp (D.osc i x y hxi hyi)
  have h2 := abs_lt.mp (E.osc j x y hxj hyj)
  exact abs_lt.mpr ⟨by linarith [h1.2,h2.1],by linarith [h1.1,h2.2]⟩

/-- Integer transition value on an overlap, with zero on absent edges. -/
noncomputable def transition {z : C(X,PhaseCircle)} {b : ℝ} (D : LiftData z b)
    (i j : Fin D.cover.n) : ℤ := by
  classical
  exact if h : D.cover.overlap i j then
    ⌊D.lift j h.choose-D.lift i h.choose⌋ else 0

theorem transition_real {z : C(X,PhaseCircle)} {b : ℝ} (D : LiftData z b)
    (hb : b+b≤1) (i j : Fin D.cover.n) (x : X)
    (hi : x ∈ D.cover.sets i) (hj : x ∈ D.cover.sets j) :
    (D.lift j x-D.lift i x) = (transition D i j:ℝ) := by
  classical
  have h : D.cover.overlap i j := ⟨x,hi,hj⟩
  unfold transition
  rw [dite_eq_left h]
  rw [difference_constant D D hb i j x h.choose hi hj h.choose_spec.1 h.choose_spec.2]
  obtain ⟨n,hn⟩ := integral_difference
    ((D.phase j h.choose h.choose_spec.2).trans (D.phase i h.choose h.choose_spec.1).symm)
  rw [hn,Int.floor_intCast]

/-- The actual Čech 1-cocycle of a finite lift cover. -/
noncomputable def cocycle {z : C(X,PhaseCircle)} {b : ℝ} (D : LiftData z b)
    (hb : b+b≤1) : D.cover.Z1 := by
  classical
  refine ⟨fun i j => (transition D i j:ℚ),?_⟩
  constructor
  · intro i j h
    simp [transition,h]
  · intro i j k x hi hj hk
    have h1 := transition_real D hb i j x hi hj
    have h2 := transition_real D hb j k x hj hk
    have h3 := transition_real D hb i k x hi hk
    have he : (transition D i j:ℝ)+(transition D j k:ℝ)=(transition D i k:ℝ) := by
      linarith
    change (transition D i j:ℚ)+(transition D j k:ℚ)=(transition D i k:ℚ)
    exact_mod_cast he

theorem cocycle_real {z : C(X,PhaseCircle)} {b : ℝ} (D : LiftData z b)
    (hb : b+b≤1) (i j : Fin D.cover.n) (x : X)
    (hi : x ∈ D.cover.sets i) (hj : x ∈ D.cover.sets j) :
    ((cocycle D hb).val i j : ℝ)=D.lift j x-D.lift i x := by
  simp only [cocycle,Rat.cast_intCast]
  exact (transition_real D hb i j x hi hj).symm

/-- The rational Čech class represented by these local lifts. -/
noncomputable def liftClass {z : C(X,PhaseCircle)} {b : ℝ} (D : LiftData z b)
    (hb : b+b≤1) : CechH1 X :=
  includeCover D.cover (Submodule.Quotient.mk (cocycle D hb))

/-- Refining a lift cover preserves the cochain by the literal index
map. In particular, an artificial empty chart has no contribution. -/
def refineLift {z : C(X,PhaseCircle)} {b : ℝ} (D : LiftData z b)
    (V : Cover X) (r : Over D.cover V id) : LiftData z b where
  cover := V
  lift i := D.lift (r.index i)
  cont i := (D.cont (r.index i)).mono (fun x hx => r.maps i x hx)
  phase i x hx := D.phase (r.index i) x (r.maps i x hx)
  osc i x y hx hy := D.osc (r.index i) x y (r.maps i x hx) (r.maps i y hy)

theorem cocycle_refine {z : C(X,PhaseCircle)} {b : ℝ} (D : LiftData z b)
    (hb : b+b≤1) (V : Cover X) (r : Over D.cover V id) :
    cocycle (refineLift D V r) hb = pullZ1 r (cocycle D hb) := by
  apply Subtype.ext
  funext i j
  by_cases h : V.overlap i j
  · obtain ⟨x,hi,hj⟩ := h
    have h1 := cocycle_real (refineLift D V r) hb i j x hi hj
    have h2 := cocycle_real D hb (r.index i) (r.index j) x
      (r.maps _ _ hi) (r.maps _ _ hj)
    have he : (cocycle (refineLift D V r) hb).val i j =
      (cocycle D hb).val (r.index i) (r.index j) := by
      apply Rat.cast_injective (α:=ℝ)
      exact h1.trans h2.symm
    change _ = V.mask (fun i j => (cocycle D hb).val (r.index i) (r.index j)) i j
    simpa [mask,show V.overlap i j from ⟨x,hi,hj⟩] using he
  · exact (off_overlap (cocycle (refineLift D V r) hb) i j h).trans
      (off_overlap (pullZ1 r (cocycle D hb)) i j h).symm

theorem liftClass_refine {z : C(X,PhaseCircle)} {b : ℝ} (D : LiftData z b)
    (hb : b+b≤1) (V : Cover X) (r : Over D.cover V id) :
    liftClass (refineLift D V r) hb = liftClass D hb := by
  unfold liftClass
  rw [cocycle_refine D hb V r]
  change includeCover V (Submodule.Quotient.mk (pullZ1 r (cocycle D hb))) = _
  rw [← pullH1_mk r,include_refine]

end Psc.C4CircleCocycle
