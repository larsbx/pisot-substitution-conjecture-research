import C4StackRelation

namespace Psc.C4StackCells
open Function Set Filter Topology Matrix
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.PeriodicPartnerLocalRealization Psc.PeriodicPartnerRealizationFinite
open Psc.PeriodicPartnerEvenTails Psc.C4StackRelation Psc.C4PhaseGeometry
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

/-- The actual stack class consists of all tilings equivalent under
same-fibre dense eventual agreement, with no arbitrary enlargement. -/
def StackMembers (A : LocalHull S) : Set (LocalHull S) := {B | StackRel P hR A B}

theorem stackMembers_finite (hβ : 1 < S.β) (A : LocalHull S) :
    (StackMembers P hR A).Finite :=
  (realizeLocal_finite_fibres P hR hβ (realizeLocal P hR A)).subset
    (fun _ h => h.1.symm)

theorem stackMembers_eq {A B : LocalHull S} (h : StackRel P hR A B) :
    StackMembers P hR A = StackMembers P hR B := by
  ext C
  exact ⟨fun h' => (stack_equivalence P hR).trans ((stack_equivalence P hR).symm h) h',
    fun h' => (stack_equivalence P hR).trans h h'⟩

def StackCut (A : LocalHull S) (x : ℝ) : Prop :=
  ∃ B ∈ StackMembers P hR A, ∃ a, (a,x) ∈ B.toHull.1

theorem cut_representative {A B : LocalHull S} (h : StackRel P hR A B) (x : ℝ) :
    StackCut P hR A x ↔ StackCut P hR B x := by
  unfold StackCut
  rw [stackMembers_eq P hR h]

/-- The finite class's union of tile boundaries has uniform separation. -/
theorem stackCut_gap (hβ : 1 < S.β) :
    ∃ δ : ℝ, 0<δ ∧ ∀ A : LocalHull S, ∀ x y : ℝ,
      StackCut P hR A x → StackCut P hR A y → |x-y|<δ → x=y := by
  obtain ⟨δ,hδ,hgap⟩ := uniform_vertex_gap P hR hβ
  refine ⟨δ,hδ,fun A x y hx hy hnear => ?_⟩
  obtain ⟨B,hB,a,ha⟩ := hx
  obtain ⟨C,hC,c,hc⟩ := hy
  exact hgap B C (a,x) (c,y) (hB.1.symm.trans hC.1) ha hc hnear

/-- At any point a stack label records all actual class-member origin
tiles with their starts relative to that point. -/
def StackLabel (A : LocalHull S) (x : ℝ) : Set (Fin 3 × ℝ) :=
  {p | ∃ B ∈ StackMembers P hR A, p = ((tileAt B.toHull x).1,(tileAt B.toHull x).2-x)}

theorem stackLabel_finite (hβ : 1 < S.β) (A : LocalHull S) (x : ℝ) :
    (StackLabel P hR A x).Finite := by
  have he : StackLabel P hR A x = (fun B : LocalHull S =>
      ((tileAt B.toHull x).1,(tileAt B.toHull x).2-x)) '' StackMembers P hR A := by
    ext p
    exact ⟨fun ⟨B,hB,hp⟩ => ⟨B,hB,hp.symm⟩,fun ⟨B,hB,hp⟩ => ⟨B,hB,hp.symm⟩⟩
  rw [he]
  exact (stackMembers_finite P hR hβ A).image _

theorem stackLabel_nonempty (A : LocalHull S) (x : ℝ) :
    (StackLabel P hR A x).Nonempty :=
  ⟨_,A,stack_reflexive P hR A,rfl⟩

theorem stackLabel_rep {A B : LocalHull S} (h : StackRel P hR A B) (x : ℝ) :
    StackLabel P hR A x = StackLabel P hR B x := by
  unfold StackLabel
  rw [stackMembers_eq P hR h]

/-- A cut label contains at least one tile with relative start zero. -/
theorem zero_start_in_label {A : LocalHull S} {x : ℝ} (hx : StackCut P hR A x) :
    ∃ a, (a,0) ∈ StackLabel P hR A x := by
  obtain ⟨B,hB,a,ha⟩ := hx
  refine ⟨a,B,hB,?_⟩
  have h := tileAt_eq ha (show x∈S.supp (a,x) from ⟨le_rfl,by simp [S.ℓ_pos a]⟩)
  rw [h]
  simp

/-- At actual stack cuts, only finitely many normalized stack labels
are possible, uniformly over the entire ordinary hull. -/
theorem finite_stack_alphabet (hβ : 1 < S.β) :
    ∃ L : Set (Set (Fin 3 × ℝ)), L.Finite ∧ ∀ A : LocalHull S, ∀ x : ℝ,
      StackCut P hR A x → StackLabel P hR A x ∈ L := by
  obtain ⟨D,hD,hOff⟩ := finite_overlap_offsets P hR hβ
  let E : Set (Fin 3 × ℝ) := (univ : Set (Fin 3)) ×ˢ D
  refine ⟨𝒫 E,(finite_univ.prod hD).powerset,fun A x hx => ?_⟩
  obtain ⟨B,hB,a,ha⟩ := hx
  intro p hp
  obtain ⟨C,hC,rfl⟩ := hp
  let q := tileAt C.toHull x
  have hq := tileAt_spec C.toHull x
  have hsame : torusRealize P hR C.toHull=torusRealize P hR B.toHull :=
    congrArg (fun z : Solenoid S => z.1 0) (hC.1.symm.trans hB.1)
  exact ⟨trivial,hOff _ _ q (a,x) hsame hq.1 ha
    ⟨x,hq.2,⟨le_rfl,by simp [S.ℓ_pos a]⟩⟩⟩

/-- The next cut is the earliest right endpoint of the class-member tiles
covering x. Every possible label thus determines its physical length. -/
theorem next_cut_of_label (hβ : 1 < S.β) (A : LocalHull S) (x : ℝ) :
    ∃ d : ℝ, 0<d ∧ StackCut P hR A (x+d) ∧
      (∀ y, x<y → y<x+d → ¬ StackCut P hR A y) ∧
      (∃ p ∈ StackLabel P hR A x, d=p.2+S.ℓ p.1) ∧
      (∀ p ∈ StackLabel P hR A x, d≤p.2+S.ℓ p.1) := by
  obtain ⟨p,hp,hmin⟩ := Set.exists_min_image (StackLabel P hR A x)
    (fun p : Fin 3 × ℝ => p.2+S.ℓ p.1) (stackLabel_finite P hR hβ A x)
    (stackLabel_nonempty P hR A x)
  obtain ⟨B,hB,hp⟩ := hp
  subst p
  let q := tileAt B.toHull x
  let d := q.2-x+S.ℓ q.1
  have hq := tileAt_spec B.toHull x
  have hd : 0<d := by dsimp [d,q]; linarith [hq.2.2]
  obtain ⟨c,hc⟩ := start_after B.toHull.2.1 hq.1
  refine ⟨d,hd,⟨B,hB,c,?_⟩,?_,⟨_,⟨B,hB,rfl⟩,rfl⟩,?_⟩
  · change (c,x+d) ∈ B.toHull.1
    have he : x+d=q.2+S.ℓ q.1 := by dsimp [d]; ring
    rwa [he]
  · intro y hy hy' ⟨C,hC,a,ha⟩
    let r := tileAt C.toHull x
    have hr := tileAt_spec C.toHull x
    have hm : d≤r.2-x+S.ℓ r.1 := by
      exact hmin _ ⟨C,hC,rfl⟩
    have hyr : y∈S.supp r := ⟨by linarith [hr.2.1],by linarith⟩
    have hya : y∈S.supp (a,y) := ⟨le_rfl,by simp [S.ℓ_pos a]⟩
    have he := (C.toHull.2.1 y).unique ⟨hr.1,hyr⟩ ⟨ha,hya⟩
    have he' := congrArg Prod.snd he
    change r.2=y at he'
    linarith [hr.2.1]
  · intro p hp
    exact hmin p hp

end Psc.C4StackCells
