import C4StackInflation

namespace Psc.C4StackSubstitution
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.C4StackRelation Psc.C4StackCells Psc.C4LiteralStackPaths Psc.C4StackInflation
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

def realizedLabels : Set Label :=
  {L | ∃ A : LocalHull S, ∃ a b : ℝ, StackStep P hR A a b L}

abbrev RealizedLabel := ↥(realizedLabels P hR)

theorem realizedLabels_finite (hβ : 1<S.β) : (realizedLabels P hR).Finite := by
  obtain ⟨F,hF,hmem⟩ := finite_stack_alphabet P hR hβ
  apply hF.subset
  rintro L ⟨A,a,b,h⟩
  rw [h.2.2.2.2]
  exact hmem A a h.1

noncomputable def witness (L : RealizedLabel P hR) : LocalHull S × ℝ × ℝ :=
  ⟨L.property.choose,L.property.choose_spec.choose,L.property.choose_spec.choose_spec.choose⟩

theorem witness_spec (L : RealizedLabel P hR) :
    StackStep P hR (witness P hR L).1 (witness P hR L).2.1 (witness P hR L).2.2 L.val :=
  L.property.choose_spec.choose_spec.choose_spec

noncomputable def cellLength (L : RealizedLabel P hR) : ℝ :=
  (witness P hR L).2.2-(witness P hR L).2.1

theorem cellLength_pos (L : RealizedLabel P hR) : 0<cellLength P hR L :=
  sub_pos.mpr (witness_spec P hR L).2.2.1

theorem cellLength_eq (hβ : 1<S.β) {L : RealizedLabel P hR}
    {A : LocalHull S} {a b : ℝ} (h : StackStep P hR A a b L.val) :
    cellLength P hR L=b-a :=
  same_label_length P hR hβ (witness_spec P hR L) h

theorem path_labels_realized {A : LocalHull S} {a b : ℝ} {w : List Label}
    (h : StackPath P hR A a b w) : ∀ L ∈ w, L∈realizedLabels P hR := by
  induction h with
  | nil => simp
  | @cons a b c L w hs ht ih =>
    intro M hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨A,a,b,hs⟩
    · exact ih M hm

/-- Lift a literal path to the finite alphabet, retaining its exact
ordered labels including multiplicities. -/
noncomputable def liftPath (w : List Label)
    (h : ∀ L∈w, L∈realizedLabels P hR) : List (RealizedLabel P hR) :=
  w.attach.map (fun L => ⟨L.val,h L.val L.property⟩)

theorem liftPath_map (w : List Label) (h : ∀ L∈w, L∈realizedLabels P hR) :
    (liftPath P hR w h).map Subtype.val=w := by
  simp [liftPath,List.map_map,Function.comp_def]

theorem liftPath_sum (hβ : 1<S.β) {A : LocalHull S} {a b : ℝ}
    {w : List Label} (h : StackPath P hR A a b w) :
    ((liftPath P hR w (path_labels_realized P hR h)).map (cellLength P hR)).sum=b-a := by
  induction h with
  | nil => simp [liftPath]
  | @cons a b c L w hs ht ih =>
    have he : liftPath P hR (L::w) (path_labels_realized P hR (.cons hs ht)) =
      (⟨L,⟨A,a,b,hs⟩⟩ : RealizedLabel P hR)::liftPath P hR w (path_labels_realized P hR ht) := by
      apply List.map_injective_iff.mpr Subtype.val_injective
      change (liftPath P hR (L::w) _).map Subtype.val =
        (⟨L,⟨A,a,b,hs⟩⟩ :: liftPath P hR w _).map Subtype.val
      rw [liftPath_map,List.map_cons,liftPath_map]
    rw [he,List.map_cons,List.sum_cons,ih,cellLength_eq P hR hβ hs]
    ring

theorem path_of_inflated_witness (hβ : 1<S.β) (L : RealizedLabel P hR) :
    ∃ w, StackPath P hR (PeriodicPartnerLocalTopology.inflate S (witness P hR L).1)
      (S.β*(witness P hR L).2.1) (S.β*(witness P hR L).2.2) w := by
  have h := witness_spec P hR L
  exact exists_path P hR hβ _ (mul_le_mul_of_nonneg_left h.2.2.1.le S.β_pos.le)
    (inflateCut P hR h.1) (inflateCut P hR h.2.1)

noncomputable def stackWord (hβ : 1<S.β) (L : RealizedLabel P hR) :
    List (RealizedLabel P hR) :=
  let w := (path_of_inflated_witness P hR hβ L).choose
  liftPath P hR w (path_labels_realized P hR (path_of_inflated_witness P hR hβ L).choose_spec)

theorem stackWord_ne_nil (hβ : 1<S.β) (L : RealizedLabel P hR) :
    stackWord P hR hβ L ≠ [] := by
  intro he
  have h := liftPath_sum P hR hβ (path_of_inflated_witness P hR hβ L).choose_spec
  change ((stackWord P hR hβ L).map (cellLength P hR)).sum =
    S.β*(witness P hR L).2.2-S.β*(witness P hR L).2.1 at h
  rw [he] at h
  simp at h
  have hpos := mul_pos S.β_pos (cellLength_pos P hR L)
  unfold cellLength at hpos
  nlinarith

/-- Actual finite stack-cell substitution. All word images are literal
inflated paths, with their actual positive length and the same dilation. -/
noncomputable def stackSubst (hβ : 1<S.β) : LengthSubst (RealizedLabel P hR) where
  σ := stackWord P hR hβ
  ne_nil := stackWord_ne_nil P hR hβ
  ℓ := cellLength P hR
  ℓ_pos := cellLength_pos P hR
  β := S.β
  eigen L := by
    have h := liftPath_sum P hR hβ (path_of_inflated_witness P hR hβ L).choose_spec
    change ((stackWord P hR hβ L).map (cellLength P hR)).sum =
      S.β*(witness P hR L).2.2-S.β*(witness P hR L).2.1 at h
    rw [h]
    unfold cellLength
    ring

/-- The substitution word matches every occurrence, not just the witness
used to choose its definition. -/
theorem stackWord_occurrence (hβ : 1<S.β) {L : RealizedLabel P hR}
    {A : LocalHull S} {a b : ℝ} (h : StackStep P hR A a b L.val) :
    StackPath P hR (PeriodicPartnerLocalTopology.inflate S A) (S.β*a) (S.β*b)
      ((stackWord P hR hβ L).map Subtype.val) := by
  obtain ⟨v,hv⟩ := exists_path P hR hβ (PeriodicPartnerLocalTopology.inflate S A)
    (mul_le_mul_of_nonneg_left h.2.2.1.le S.β_pos.le) (inflateCut P hR h.1) (inflateCut P hR h.2.1)
  have he := inflated_path_deterministic P hR hβ (witness_spec P hR L) h
    (path_of_inflated_witness P hR hβ L).choose_spec hv
  unfold stackWord
  rw [liftPath_map,he]
  exact hv

end Psc.C4StackSubstitution
