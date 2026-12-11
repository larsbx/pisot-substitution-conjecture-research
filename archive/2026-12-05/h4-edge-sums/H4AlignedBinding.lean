/- Candidate consumer of an exact path-aligned partition certificate.
   The remaining construction is geometric: interval membership and the
   literal oriented subedge list. No cochain equality is assumed here. -/
import H4LiteralWord

set_option autoImplicit false

namespace Psc.H4AlignedBinding
open Psc.H4Cech Psc.H4Cech.Cover Psc.H4PartitionNaturality
open Psc.H4OpenStars Psc.H4LiteralWord Psc.BDCohomology

def walkSteps {ι : Type*} (a : ℕ → ι) : ℕ → List (ι × ι)
  | 0 => []
  | k+1 => walkSteps a k ++ [(a k,a (k+1))]

def stepSum {ι : Type*} (c : ι → ι → ℚ) (w : List (ι × ι)) : ℚ :=
  (w.map fun p => c p.1 p.2).sum

theorem walkSteps_sum {ι : Type*} (c : ι → ι → ℚ) (a : ℕ → ι) (m : ℕ) :
    stepSum c (walkSteps a m) = walkSum c a m := by
  induction m with
  | zero => simp [stepSum,walkSteps]
  | succ m ih =>
    rw [walkSum_succ,← ih]
    simp [walkSteps,stepSum,List.sum_append]

def erasePauses {ι : Type*} [DecidableEq ι] : List (ι × ι) → List (ι × ι)
  | [] => []
  | (i,j)::r => if i=j then erasePauses r else (i,j)::erasePauses r

theorem erasePauses_sum {ι : Type*} [DecidableEq ι] (c : ι → ι → ℚ)
    (hd : ∀ i, c i i=0) :
    ∀ w : List (ι × ι), stepSum c (erasePauses w) = stepSum c w
  | [] => rfl
  | (i,j)::r => by
    by_cases h : i=j
    · subst j
      simp [erasePauses,stepSum,hd,show ((erasePauses r).map fun p => c p.1 p.2).sum =
        (r.map fun p => c p.1 p.2).sum from erasePauses_sum c hd r]
    · simp [erasePauses,h,stepSum,show ((erasePauses r).map fun p => c p.1 p.2).sum =
        (r.map fun p => c p.1 p.2).sum from erasePauses_sum c hd r]

section LiteralBlocks

variable {α K : Type*} [Fintype α] [DecidableEq α] [TopologicalSpace K]
variable (D : Data α) (P : Presentation (K := K) (bdSrc D) (bdTgt D))

noncomputable abbrev targetCover := starCover (bdSrc D) (bdTgt D) P 2

/-- Fixed mesh-2 target block: three oriented subedges, in order. -/
noncomputable def block (e : BDEdge D) :
    List (Fin (targetCover D P).n × Fin (targetCover D P).n) :=
  [(starSrc _ _ P 2 (e,0),starTgt _ _ P 2 (e,0)),
   (starSrc _ _ P 2 (e,1),starTgt _ _ P 2 (e,1)),
   (starSrc _ _ P 2 (e,2),starTgt _ _ P 2 (e,2))]

noncomputable def integral (c : (targetCover D P).Z1) (e : BDEdge D) : ℚ :=
  ∑ j : Fin 3, c.val (starSrc _ _ P 2 (e,j)) (starTgt _ _ P 2 (e,j))

theorem block_sum (c : (targetCover D P).Z1) (e : BDEdge D) :
    stepSum c.val (block D P e) = integral D P c e := by
  simp [stepSum,block,integral,Fin.sum_univ_three,add_assoc]

/-- A raw flap outside the legal language has no block. Actual image paths
    cannot contain one, by image_flap_legal. -/
noncomputable def rawBlock : RawEdge α →
    List (Fin (targetCover D P).n × Fin (targetCover D P).n)
  | .inl a => block D P (.inl a)
  | .inr p => if h : p ∈ D.L then block D P (.inr ⟨p,h⟩) else []

theorem rawBlock_sum (c : (targetCover D P).Z1) (x : RawEdge α) :
    stepSum c.val (rawBlock D P x) = rawValue D (integral D P c) x := by
  cases x with
  | inl a => exact block_sum D P c (.inl a)
  | inr p =>
    by_cases h : p ∈ D.L
    · simp [rawBlock,rawValue,flapVal,h,block_sum]
    · simp [rawBlock,rawValue,flapVal,h,stepSum]

noncomputable def literalSubedges (e : BDEdge D) :
    List (Fin (targetCover D P).n × Fin (targetCover D P).n) :=
  (imagePath D e).flatMap (rawBlock D P)

private theorem flatMap_sum (c : (targetCover D P).Z1) (w : List (RawEdge α)) :
    stepSum c.val (w.flatMap (rawBlock D P)) =
      (w.map (rawValue D (integral D P c))).sum := by
  induction w with
  | nil => rfl
  | cons a r ih =>
    have h := rawBlock_sum D P c a
    simp only [List.flatMap_cons,stepSum,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons] at h ih ⊢
    rw [h,ih]

theorem literal_subedges_sum (c : (targetCover D P).Z1) (e : BDEdge D) :
    stepSum c.val (literalSubedges D P e) = bdMap₁ D (integral D P c) e := by
  unfold literalSubedges
  rw [flatMap_sum D P c,image_sum_eq_bdMap]

end LiteralBlocks

section Actual

open Function Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerFixedPointHull Psc.H4CollarHull Psc.H4GraphRealization
open Psc.H4Binding

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable (S : LengthSubst α) (ε : ℝ) (hε : 0<ε) (hsmall : ∀ a, 2*ε<S.ℓ a)
variable (hβ : 1<S.β) {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)
variable (hcompressed : ∀ a, 2*(S.β*ε)<S.ℓ a)

noncomputable abbrev pres := collarPresentation S ε hε hsmall hβ hprim
noncomputable abbrev G := compressedBond S ε hε hβ hprim hcompressed

variable (mesh : ℕ)
variable (over : Over (actualStars S ε hε hsmall hβ hprim 2)
    (actualStars S ε hε hsmall hβ hprim mesh) (G S ε hε hβ hprim hcompressed))

/-- A path certificate for a single actual source edge. The labels are
    independent of the cocycle. The last field is an ordered LIST identity,
    not a sum equality: it cannot forget orientation, multiplicity or a
    transient flap. The certificate may retain explicit constant pauses. -/
structure AlignedEdge (f : Edge S) where
  steps : ℕ
  positive : 0<steps
  time : ℕ → ℝ
  label : ℕ → Fin (actualStars S ε hε hsmall hβ hprim 2).n
  strict : ∀ i j : ℕ, i<j → j≤steps → time i<time j
  start : time 0=0
  finish : time steps=1
  first : uniformWalk _ _ (pres S ε hε hsmall hβ hprim) _
    (G S ε hε hβ hprim hcompressed) mesh over f 0 = label 0
  last : uniformWalk _ _ (pres S ε hε hsmall hβ hprim) _
    (G S ε hε hβ hprim hcompressed) mesh over f (mesh+1) = label steps
  inside : ∀ j < steps, ∀ x : ℝ, time j<x → x<time (j+1) →
    edgeTrace _ _ (pres S ε hε hsmall hβ hprim) (G S ε hε hβ hprim hcompressed) f x
      ∈ (actualStars S ε hε hsmall hβ hprim 2).sets (label j) ∧
    edgeTrace _ _ (pres S ε hε hsmall hβ hprim) (G S ε hε hβ hprim hcompressed) f x
      ∈ (actualStars S ε hε hsmall hβ hprim 2).sets (label (j+1))
  literal : erasePauses (walkSteps label steps) =
    literalSubedges (ofSubst S) (pres S ε hε hsmall hβ hprim) f

/-- The remaining geometry supplies AlignedEdge witnesses. From those
    strictly stronger ordered/geometric facts the required exact cochain
    identity follows for EVERY rational cocycle, in the existing interface. -/
noncomputable def bindingOfAligned (fine : 2≤mesh)
    (A : ∀ f : Edge S, AlignedEdge S ε hε hsmall hβ hprim hcompressed mesh over f) :
    GeometryPathBinding S ε hε hsmall hβ hprim hcompressed where
  mesh := mesh
  fine := fine
  over := over
  edgeSums c f := by
    let a := A f
    calc
      _ = walkSum c.val a.label a.steps :=
        uniform_to_aligned _ _ (pres S ε hε hsmall hβ hprim) _
          (G S ε hε hβ hprim hcompressed) mesh over c f a.label a.time a.steps
          a.positive a.strict a.start a.finish a.first a.last a.inside
      _ = stepSum c.val (walkSteps a.label a.steps) :=
        (walkSteps_sum c.val a.label a.steps).symm
      _ = stepSum c.val (erasePauses (walkSteps a.label a.steps)) :=
        (erasePauses_sum c.val (Psc.H4NerveGraph.diagonal _ c) _).symm
      _ = stepSum c.val (literalSubedges (ofSubst S) (pres S ε hε hsmall hβ hprim) f) := by
        rw [a.literal]
      _ = _ := literal_subedges_sum (ofSubst S) (pres S ε hε hsmall hβ hprim) c f

end Actual

end Psc.H4AlignedBinding
