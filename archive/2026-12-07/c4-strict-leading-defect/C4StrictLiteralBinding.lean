/- The preceding constructed defect is bound to the *literal*
zero-return children of the actual strict system. -/
import C4StrictLeadingDefect
import PscVerif.StrictSystemCore

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Psc.C4StrictLiteralBinding
open Function Set Polynomial Module
open Psc.Binomial Psc.Reduction Psc.StrictSystem
open Psc.C4CollaredSpectrum Psc.C4TensorSpectrum
open Psc.C4StrictLeadingDefect Psc.PeriodicPartnerGradedLift

abbrev Pair := List (Fin 3) × List (Fin 3)
abbrev States (C : Finset Pair) := ↥(C : Set Pair)

variable {σ : Fin 3→List (Fin 3)} {C : Finset Pair}
variable (h : StrictSystem σ C)

/-- Restriction retains all actual child occurrences in their order,
including multiple occurrences of the same pair. -/
def children (p : States C) : List (States C) :=
  restrictedWord (fun q : Pair=>red (Psc.Binomial.subst σ q.1) (Psc.Binomial.subst σ q.2))
    (C : Set Pair) (fun _ hp _ hc=>h.closed _ hp _ hc) p

theorem children_literal (p : States C) :
    (children h p).map Subtype.val=
      red (Psc.Binomial.subst σ p.val.1) (Psc.Binomial.subst σ p.val.2) :=
  restricted_literal _ _ _ p

theorem child_top (p : States C) :
    (children h p).flatMap (fun q=>q.val.1)=p.val.1.flatMap σ := by
  change ((children h p).map (Prod.fst ∘ Subtype.val)).flatten=
    (p.val.1.map σ).flatten
  rw [← List.map_map,children_literal]
  exact red_top (equiv1_subst σ (h.isBlock p p.property).2.1).length_eq

theorem child_bottom (p : States C) :
    (children h p).flatMap (fun q=>q.val.2)=p.val.2.flatMap σ := by
  change ((children h p).map (Prod.snd ∘ Subtype.val)).flatten=
    (p.val.2.map σ).flatten
  rw [← List.map_map,children_literal]
  exact red_bot (equiv1_subst σ (h.isBlock p p.property).2.1).length_eq

theorem child_nonempty (hs : ∀ a,σ a≠[]) (p : States C) :
    children h p≠[] := by
  intro he
  have ht := child_top h p
  rw [he,List.flatMap_nil] at ht
  obtain ⟨a,w,hp⟩ := List.exists_cons_of_ne_nil (h.isBlock p p.property).1
  rw [hp,List.flatMap_cons] at ht
  exact hs a (List.append_eq_nil_iff.mp ht.symm).1

/-- No free choice of a defect map or assumed coefficient identity:
the carrier's original closed reduction system constructs it. -/
theorem literal_first_defect
    (hi : Irreducible (wordMatrix σ).charpoly) (hn : 1< |(wordMatrix σ).det|) :
    ∃ (d : ℕ),2≤d ∧ ∃ Q : ((States C)→ℚ)→ₗ[ℚ](TensorIndex d→ℚ),
      Q≠0 ∧ ∀ x,Q (edgeOp ℚ (children h) x)=(tensorPower (wordMatrix σ) d).toLin' (Q x) := by
  classical
  apply first_defect σ hi hn (children h) (fun p=>p.val.1) (fun p=>p.val.2)
    (child_top h) (child_bottom h)
  · exact fun p=>(h.isBlock p p.property).2.1
  · obtain ⟨p,hp⟩ := h.nonempty
    exact ⟨⟨p,hp⟩,h.noncoincident p hp⟩

/-- Neutral/incidence-only spectrum of the actual child count
operator is impossible in the nonunit irreducible ternary regime. -/
theorem literal_refutes_support
    (hi : Irreducible (wordMatrix σ).charpoly) (hn : 1< |(wordMatrix σ).det|) :
    ¬ (∀ {L : Type} [Field L] [Algebra ℚ L] (z : L),
        aeval z (edgeOp ℚ (children h)).charpoly=0 →
        aeval z (wordMatrix σ).charpoly=0 ∨ z=0 ∨ ∃ k : ℕ,0<k ∧ z^k=1) := by
  obtain ⟨d,hd,Q,hne,hQ⟩ := literal_first_defect h hi hn
  exact Psc.C4StrictDefectWall.defect_refutes_support (edgeOp ℚ (children h)) (wordMatrix σ)
    hi hn d hd Q hne hQ

/-- The exact remaining top-track implication is now isolated:
periodic top-track injectivity must imply the neutral cofactor bound.
The finite nonzero defect is no longer an additional premise. -/
theorem literal_not_injective_of_TT {X Y : Type*} (track : X→Y)
    (hi : Irreducible (wordMatrix σ).charpoly) (hn : 1< |(wordMatrix σ).det|)
    (hTT : Injective track → ∀ {L : Type} [Field L] [Algebra ℚ L] (z : L),
      aeval z (edgeOp ℚ (children h)).charpoly=0 →
      aeval z (wordMatrix σ).charpoly=0 ∨ z=0 ∨ ∃ k : ℕ,0<k ∧ z^k=1) :
    ¬Injective track := by
  intro hi'
  exact literal_refutes_support h hi hn (hTT hi')

end Psc.C4StrictLiteralBinding
