/- The cofinal cover comparison is instantiated on the actual hull collar,
   using the exact tile/flap endpoint gluing, not an abstract isomorphic model.
   Only path naturality remains; the witness is an explicit finite cochain sum. -/
import H4StarRefinement
import H4Binding

set_option autoImplicit false

namespace Psc.H4Binding
open Function Set Topology Module
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerFixedPointHull
open Psc.H4CollarHull Psc.H4GraphRealization Psc.H4StandardGraph
open Psc.BDCohomology Psc.H4Cech Psc.H4Cech.Cover
open Psc.H4OpenStars

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
variable (S : LengthSubst α) (ε : ℝ) (hε : 0<ε) (hsmall : ∀ a, 2*ε<S.ℓ a)
variable (hβ : 1<S.β) {e : ℕ} (hprim : ∀ a c, ∃ t, (a,t) ∈ S.supertile c e)

local instance compactHull' (S : LengthSubst α) : CompactSpace (LocalHull S) :=
  Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace

def liftLabel : (BDVertex α ⊕ (Edge S × ℝ)) → StandardKey α
  | .inl v => .inl v
  | .inr (f,r) => .inr (edgeLabel S f,r)

theorem liftLabel_injective : Injective (liftLabel S) := by
  rintro (a|⟨f,r⟩) (b|⟨g,s⟩) h <;> simp only [liftLabel,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at h
  · exact congrArg Sum.inl h
  · contradiction
  · contradiction
  · obtain ⟨hf,hr⟩ := h
    have he := edgeLabel_injective S hf
    subst g; subst s; rfl

theorem liftLabel_key (c : Cell S) :
    liftLabel S (cellKey (bdSrc (ofSubst S)) (bdTgt (ofSubst S)) c) = standardKey S c := by
  classical
  by_cases h0 : (c.2:ℝ)=0
  · simp [cellKey,standardKey,liftLabel,h0]
  · by_cases h1 : (c.2:ℝ)=1
    · simp [cellKey,standardKey,liftLabel,h0,h1]
    · simp [cellKey,standardKey,liftLabel,h0,h1]

/-- Exact quotient presentation, with every vertex incident to its own tile.
The two vertex tags make loops impossible; opposite/parallel tile and flap
edges still have separate identities. -/
noncomputable def collarPresentation : Presentation (K := Collar S ε)
    (bdSrc (ofSubst S)) (bdTgt (ofSubst S)) where
  q := cellProject S ε hβ hprim
  quotient := by
    letI : CompactSpace (Set.Icc (0:ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    letI : CompactSpace (Cell S) := inferInstance
    exact IsQuotientMap.of_surjective_continuous
      (cellProject_surjective S ε hε hsmall hβ hprim) (cellProject_continuous S ε hβ hprim)
  exact_key c d := by
    rw [cell_fibre_iff S ε hε hsmall hβ hprim,exact_gluing S ε hε hsmall]
    rw [← liftLabel_key S c,← liftLabel_key S d]
    exact ⟨fun h => liftLabel_injective S h,congrArg (liftLabel S)⟩
  no_loop f := by cases f <;> simp [bdSrc,bdTgt]
  vertex_incident v := by
    cases v with
    | inl a => exact ⟨.inl a,Or.inl rfl⟩
    | inr a => exact ⟨.inl a,Or.inr rfl⟩

/-- Actual rational Čech H¹ of the finite geometric collar, unconditionally
on recognizability (but with positive small collar and primitive word data). -/
noncomputable def actualStageIso : Psc.GraphCohomology.H1 (bdSrc (ofSubst S)) (bdTgt (ofSubst S)) ≃ₗ[ℚ] CechH1 (Collar S ε) :=
  finiteGraphCech (bdSrc (ofSubst S)) (bdTgt (ofSubst S)) (collarPresentation S ε hε hsmall hβ hprim)

noncomputable abbrev actualStars (n : ℕ) :=
  starCover (bdSrc (ofSubst S)) (bdTgt (ofSubst S)) (collarPresentation S ε hε hsmall hβ hprim) n

section PathBinding
variable (hR : Bijective (inflateH (S := S)))
variable (hcompressed : ∀ a, 2*(S.β*ε)<S.ℓ a)

noncomputable abbrev compressedBond := H4CellularGeometry.cellularBond S ε (S.β*ε) hε
  (by nlinarith [hε,hβ]) hcompressed hβ hprim

noncomputable abbrev compressedBond_cont := H4CellularGeometry.cellularBond_continuous S ε (S.β*ε) hε
  (by nlinarith [hε,hβ]) hcompressed hβ hprim

/-- A uniform source star cover refining the pulled-back target star cover
always exists. This does not yet assert its literal path sums. -/
theorem compressedBond_mesh_refines : ∃ n : ℕ, 2≤n ∧ Nonempty
    (Over (actualStars S ε hε hsmall hβ hprim 2) (actualStars S ε hε hsmall hβ hprim n)
      (compressedBond S ε hε hβ hprim hcompressed)) := by
  let f := compressedBond S ε hε hβ hprim hcompressed
  have hf : Continuous f := compressedBond_cont S ε hε hβ hprim hcompressed
  let U := actualStars S ε hε hsmall hβ hprim 2
  let W := U.preimage f hf
  obtain ⟨d,hd,h⟩ := star_cofinal (bdSrc (ofSubst S)) (bdTgt (ofSubst S))
    (collarPresentation S ε hε hsmall hβ hprim) W
  obtain ⟨n,hn⟩ := exists_nat_gt (1/d)
  let m := n+2
  have hm : 0 < ((m+1:ℕ):ℝ) := by positivity
  have hsmall' : 1/((m+1:ℕ):ℝ)<d := by
    apply (div_lt_iff₀ hm).mpr
    have hn' : 1 < (n:ℝ)*d := (div_lt_iff₀ hd).mp hn
    have hle : (n:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (show n≤m+1 by dsimp [m]; omega)
    nlinarith [mul_le_mul_of_nonneg_right hle hd.le]
  exact ⟨m,by dsimp [m]; omega,⟨(U.preimageOver f hf).comp (h m hsmall').some⟩⟩

/-- A geometric path refinement and its literal cochain sums. The refinement
itself must map each source star into the selected target star under the
actual compressed inflation. The remaining cochain equality uses the exact
`bdMap₁` (every child tile and consecutive legal flap), never a rank test. -/
structure GeometryPathBinding where
  mesh : ℕ
  fine : 2≤mesh
  over : Over (actualStars S ε hε hsmall hβ hprim 2) (actualStars S ε hε hsmall hβ hprim mesh)
    (compressedBond S ε hε hβ hprim hcompressed)
  edgeSums : ∀ c : (actualStars S ε hε hsmall hβ hprim 2).Z1, ∀ f : Edge S,
    (∑ j : Fin (mesh+1), c.val (over.index (starSrc _ _ (collarPresentation S ε hε hsmall hβ hprim) mesh (f,j)))
      (over.index (starTgt _ _ (collarPresentation S ε hε hsmall hβ hprim) mesh (f,j)))) =
      bdMap₁ (ofSubst S) (fun f' => ∑ j : Fin 3, c.val (starSrc _ _ (collarPresentation S ε hε hsmall hβ hprim) 2 (f',j))
        (starTgt _ _ (collarPresentation S ε hε hsmall hβ hprim) 2 (f',j))) f

noncomputable def comparisonOfGeometryPaths (B : GeometryPathBinding S ε hε hsmall hβ hprim hcompressed) :
    FiniteStageComparison S hε hβ where
  iso := actualStageIso S ε hε hsmall hβ hprim
  commute x := by
    have he := finiteGraphCech_natural_of_edgeSums (bdSrc (ofSubst S)) (bdTgt (ofSubst S))
      (collarPresentation S ε hε hsmall hβ hprim) B.mesh
      (compressedBond S ε hε hβ hprim hcompressed) (compressedBond_cont S ε hε hβ hprim hcompressed)
      (bdH1Map (ofSubst S)) B.fine B.over (by
        intro c
        change (Submodule.Quotient.mk _ : Psc.GraphCohomology.H1 _ _) = Submodule.Quotient.mk _
        exact congrArg Submodule.Quotient.mk (funext (B.edgeSums c))) x
    change actualStageIso S ε hε hsmall hβ hprim (bdH1Map (ofSubst S) x) =
      pullCech (compressedBond S ε hε hβ hprim hcompressed) (compressedBond_cont S ε hε hβ hprim hcompressed)
        (actualStageIso S ε hε hsmall hβ hprim x) at he
    have hh := H4CellularGeometry.cellularBond_cech S ε (S.β*ε) hε (by nlinarith [hε,hβ]) hcompressed hβ hprim
    exact he.trans (LinearMap.congr_fun hh _)

/-- The only remaining path witness is a geometric refinement and elementary
edge sums. Everything after it, including actual hull Čech continuity, is
derived by the compiled proofs. -/
noncomputable def h4OfGeometryPaths (B : GeometryPathBinding S ε hε hsmall hβ hprim hcompressed) :
    BDH1 (ofSubst S) ≃ₗ[ℚ] CechH1 (LocalHull S) :=
  h4OfStageComparison S hε hβ hR (comparisonOfGeometryPaths S ε hε hsmall hβ hprim hcompressed B)

theorem h4OfGeometryPaths_equivariant (B : GeometryPathBinding S ε hε hsmall hβ hprim hcompressed)
    (z : BDH1 (ofSubst S)) :
    h4OfGeometryPaths S ε hε hsmall hβ hprim hR hcompressed B
      (stationMap (bdH1Map (ofSubst S)) (bdH1Map (ofSubst S)) (bdH1Map (ofSubst S)) (fun _ => rfl) z) =
    pullCech (PeriodicPartnerLocalTopology.inflate S) (continuous_inflate S)
      (h4OfGeometryPaths S ε hε hsmall hβ hprim hR hcompressed B z) :=
  h4OfStageComparison_equivariant S hε hβ hR
    (comparisonOfGeometryPaths S ε hε hsmall hβ hprim hcompressed B) z

end PathBinding
end Psc.H4Binding
