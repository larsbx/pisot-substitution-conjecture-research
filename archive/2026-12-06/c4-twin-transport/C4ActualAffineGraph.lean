import C4AffineGraph

namespace Psc.C4ActualAffineGraph
open Function Set Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.H4CollarHull Psc.H4GraphRealization Psc.BDCohomology
open Psc.C4AffineCollarCharts Psc.C4AffineSegments Psc.C4AffineChains
open Psc.C4AffineSubdivision Psc.C4AffineGraph
open Psc.C4CollarChainBound Psc.C4CollarChainQuotient
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))
variable (ε : ℝ) (hβ : 1<S.β) {e : ℕ}
variable (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)

noncomputable def quotientMark (x : Mark S×ℝ) : ChainCollar P hR ε :=
  Quotient.mk (chainSetoid P hR ε) (pmark ε hβ hprim x)

theorem mark_lengths (hε : 0<ε) (hsmall : ∀ a : Fin 3, 2*ε<S.ℓ a)
    (m : Mark S) : lo ε m<hi ε m := by
  cases m with
  | inl a => change ε<S.ℓ a-ε; linarith [hsmall a]
  | inr p => change -ε<ε; linarith

/-- An actual chain-collar quotient is covered by finitely many
subdivided physical cells with exactly the saturated affine relation. -/
theorem actual_affine_binding (hε : 0<ε) (hsmall : ∀ a : Fin 3, 2*ε<S.ℓ a)
    (hno : NoSmallDenseShift S (ε/2)) :
    ∃ F : Set (Segment (Mark S)), Binding (l:=lo ε) (r:=hi ε) (F:=F)
      (quotientMark P hR ε hβ hprim) := by
  obtain ⟨F,hF,he⟩ := finite_chain_segments P hR ε hβ hprim hε hsmall hno
  have href : ∀ x : Mark S×ℝ, domain (lo ε) (hi ε) x → R F x x := by
    intro x hx
    exact (he x x).mp ⟨hx,hx,Relation.EqvGen.refl _⟩
  have hreg : ∀ x y, R F x y → domain (lo ε) (hi ε) x ∧ domain (lo ε) (hi ε) y := by
    intro x y hh
    have h := (he x y).mpr hh
    exact ⟨h.1,h.2.1⟩
  have hsym : ∀ x y, R F x y → R F y x := by
    intro x y hh
    obtain ⟨hx,hy,h⟩ := (he x y).mpr hh
    exact (he y x).mp ⟨hy,hx,Relation.EqvGen.symm _ _ h⟩
  have htrans : ∀ x y z, R F x y → R F y z → R F x z := by
    intro x y z hxy hyz
    obtain ⟨hx,hy,h⟩ := (he x y).mpr hxy
    obtain ⟨_,hz,h'⟩ := (he y z).mpr hyz
    exact (he x z).mp ⟨hx,hz,Relation.EqvGen.trans _ _ _ h h'⟩
  refine ⟨F,⟨⟨hreg,href,hsym,htrans,mark_lengths ε hε hsmall⟩,hF,?_,?_,?_⟩⟩
  · intro x y
    change Segment.RelSet F x y ↔ _
    rw [← he]
    constructor
    · rintro ⟨hx,hy,h⟩
      exact ⟨hx,hy,Quotient.sound h⟩
    · rintro ⟨hx,hy,h⟩
      exact ⟨hx,hy,Quotient.exact h⟩
  · intro k
    obtain ⟨z,rfl⟩ := Quotient.exists_rep k
    obtain ⟨x,hx,he⟩ := mark_cover ε hβ hprim hε hsmall z
    exact ⟨x,hx,congrArg (Quotient.mk (chainSetoid P hR ε)) he⟩
  · intro m
    exact continuous_quotient_mk'.comp (markProject_continuous ε hβ hprim m)

/-- The actual local chain-collar quotient is homeomorphic to a finite
oriented interval graph. This is not a graph-spectrum claim; the
remaining bonding-path and spectral bindings are separate. -/
theorem actual_finite_graph (hε : 0<ε) (hsmall : ∀ a : Fin 3, 2*ε<S.ℓ a)
    (hno : NoSmallDenseShift S (ε/2)) :
    ∃ F : Set (Segment (Mark S)),
      Binding (l:=lo ε) (r:=hi ε) (F:=F) (quotientMark P hR ε hβ hprim) ∧
      Nonempty (RealizedGraph (l:=lo ε) (r:=hi ε) (F:=F)
        (quotientMark P hR ε hβ hprim) ≃ₜ ChainCollar P hR ε) := by
  obtain ⟨F,B⟩ := actual_affine_binding P hR ε hβ hprim hε hsmall hno
  letI : T2Space (ChainCollar P hR ε) := chainCollarHausdorff P hR hβ hε hno
  exact ⟨F,B,⟨graphHomeomorph _ B⟩⟩

end Psc.C4ActualAffineGraph
