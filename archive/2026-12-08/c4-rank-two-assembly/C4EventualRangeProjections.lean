/- The actual endpoint projections of the eventual-range graph.
   Preserve its independent cycle inequality. -/
import PscVerif.BargeDiamondConnected
import C4CollaredSpectrum
import Mathlib.LinearAlgebra.Determinant
import PscVerif.PeriodicPartnerHullPatches
import PscVerif.PeriodicPartnerHullLeft

set_option autoImplicit false
namespace Psc.C4EventualRangeProjections
open Function Set Matrix
open Psc.GraphCohomology Psc.C4CollaredSpectrum
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerFixedPointHull Psc.PeriodicPartnerFixedPointParity
open Psc.PeriodicPartnerEvenTails Psc.BDCohomology

variable (S : LengthSubst (Fin 3))

/-- Every letter occurs in a genuine legal hull under the actual
primitive supertile occurrence condition. -/
theorem letter_occurs (hβ : 1<S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e) (a : Fin 3) :
    ∃ (T : S.Hull) (t : ℝ), (a,t)∈T.val := by
  obtain ⟨T⟩ := S.hull_nonempty hβ
  obtain ⟨c,x,hx⟩ := S.contains_supertile_of_level hβ.le T e
  obtain ⟨t,ht⟩ := hprim a c
  refine ⟨T,t+x,hx ?_⟩
  change (a,t+x + -x) ∈ S.supertile c e
  simpa using ht

/-- Both sides of a letter have genuine legal incident seams.
Use the actual tiling neighbors, shifted to their common raw cut. -/
theorem incident_legal (hβ : 1<S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e) (a : Fin 3) :
    (∃ b,(b,a)∈legalSeams S) ∧ (∃ b,(a,b)∈legalSeams S) := by
  obtain ⟨T,t,ht⟩ := letter_occurs S hβ hprim a
  obtain ⟨b,hb⟩ := endsAt_of_startsAt_finite (T:=T) (b:=a) ht
  obtain ⟨c,hc⟩ := start_after T.property.1 ht
  constructor
  · refine ⟨b,mem_legalSeams_of_origin S (T:=LengthSubst.translate t T) ?_ ?_⟩
    · change (b,-S.ℓ b+t)∈T.val
      change (b,t-S.ℓ b)∈T.val at hb
      simpa only [sub_eq_add_neg,add_comm] using hb
    · change (a,0+t)∈T.val
      simpa using ht
  · refine ⟨c,mem_legalSeams_of_origin S (T:=LengthSubst.translate (t+S.ℓ a) T) ?_ ?_⟩
    · change (a,-S.ℓ a+(t+S.ℓ a))∈T.val
      convert ht using 2 <;> ring
    · change (c,0+(t+S.ℓ a))∈T.val
      simpa using hc

/-- Iterate the literal flap on an actual legal seam, not on arbitrary
pairs of legal letters. -/
theorem legal_iterated_flap {a b : Fin 3} (h : (a,b)∈legalSeams S)
    (n : ℕ) : (S.lastLetter^[n] a,S.firstLetter^[n] b)∈legalSeams S := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact flap_mem_legalSeams S ih

/-- Keep a periodic endpoint fixed while advancing the other endpoint
past its finite transient. No enumeration of all endpoint maps. -/
theorem periodic_mate (f g : Fin 3→Fin 3) {a b : Fin 3}
    (ha : a∈periodicLetters f) :
    ∃ n : ℕ, f^[n] a=a ∧ g^[n] b∈periodicLetters g := by
  let N := (Fintype.card (Fin 3)).factorial
  have hN : 0<N := Nat.factorial_pos _
  have hf : f^[N] a=a := mem_fixedLetters.mp ha
  obtain ⟨m,k,hk,hper⟩ := exists_periodic_iterate g b
  have hm : g^[m] b ∈ periodicPts g := mk_mem_periodicPts hk hper
  refine ⟨N*m,?_,?_⟩
  · rw [iterate_mul]
    exact Function.IsFixedPt.iterate hf m
  · have hle : m≤N*m := Nat.le_mul_of_pos_left _ hN
    have he : N*m-m+m=N*m := Nat.sub_add_cancel hle
    rw [← he,iterate_add_apply]
    exact mem_periodicLetters.mpr (((bijOn_periodicPts g).mapsTo.iterate (N*m-m)) hm)

/-- Every actual periodic last-letter is the left endpoint of an
actual eventual legal seam. -/
theorem left_projection (hβ : 1<S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e) :
    (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).image Prod.fst =
      periodicLetters S.lastLetter := by
  ext a
  constructor
  · intro ha
    obtain ⟨⟨b,c⟩,hp,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_product.mp (Finset.mem_inter.mp hp).1).1
  · intro ha
    obtain ⟨b,hb⟩ := (incident_legal S hβ hprim a).2
    obtain ⟨n,hn,hper⟩ := periodic_mate S.lastLetter S.firstLetter (b:=b) ha
    have hleg := legal_iterated_flap S hb n
    rw [hn] at hleg
    exact Finset.mem_image.mpr ⟨(a,S.firstLetter^[n] b),Finset.mem_inter.mpr
      ⟨Finset.mem_product.mpr ⟨ha,hper⟩,hleg⟩,rfl⟩

/-- The analogous actual first-letter coverage, with the right
periodic endpoint kept fixed. -/
theorem right_projection (hβ : 1<S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e) :
    (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).image Prod.snd =
      periodicLetters S.firstLetter := by
  ext a
  constructor
  · intro ha
    obtain ⟨⟨b,c⟩,hp,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_product.mp (Finset.mem_inter.mp hp).1).2
  · intro ha
    obtain ⟨b,hb⟩ := (incident_legal S hβ hprim a).1
    obtain ⟨n,hn,hper⟩ := periodic_mate S.firstLetter S.lastLetter (b:=b) ha
    have hleg := legal_iterated_flap S hb n
    rw [hn] at hleg
    exact Finset.mem_image.mpr ⟨(S.lastLetter^[n] b,a),Finset.mem_inter.mpr
      ⟨Finset.mem_product.mpr ⟨hper,ha⟩,hleg⟩,rfl⟩

/-- Under the actual primitive expansion hypotheses only the
independent finite eventual-range cycle inequality remains. -/
theorem eventualRange_of_cycle (hβ : 1<S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
    (hcycle : (periodicLetters S.lastLetter).card + (periodicLetters S.firstLetter).card ≤
      (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).card) :
    EventualRange S :=
  ⟨left_projection S hβ hprim,right_projection S hβ hprim,hcycle⟩

/-- The primitive physical occurrence premise supplies the actual
full iterated image used in the model's connectivity theorem. -/
theorem primitive_full_word {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e) :
    ∃ k c,∀ a,a∈S.iterWord k c := by
  refine ⟨e,0,?_⟩
  intro a
  obtain ⟨x,hx⟩ := hprim a 0
  rw [S.supertile_eq_place] at hx
  have hl (w : List (Fin 3)) (t : ℝ) :
      (S.place w t).map Prod.fst=w := by
    induction w generalizing t with
    | nil => rfl
    | cons b w ih => simp [LengthSubst.place,ih]
  have hm := List.mem_map_of_mem (f:=Prod.fst) hx
  rwa [hl] at hm

/-- The actual transposed BD tile cochain is injective by the
nonzero determinant of the literal rational incidence. -/
theorem incidence_cochain_injective (hdet : (wordMatrix S.σ).det≠0) :
    Injective (incT (ofSubst S)) := by
  rw [← LinearMap.ker_eq_bot]
  by_contra hk
  have hz := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk
  have hmat := wordPull_transpose S.σ
  change LinearMap.toMatrix (Pi.basisFun ℚ (Fin 3)) (Pi.basisFun ℚ (Fin 3))
    (incT (ofSubst S))=(wordMatrix S.σ)ᵀ at hmat
  have h := congrArg Matrix.det hmat
  rw [LinearMap.det_toMatrix,Matrix.det_transpose,hz] at h
  exact hdet h.symm

/-- Bind the existing graph/model H3 equivalence to the actual
primitive incidence and legal seams. Do not assume connected ER
or the dimension lower bound follows from rank two. -/
theorem cycle_iff_dimension {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
    (hdet : (wordMatrix S.σ).det≠0)
    (hconn : Connected (erSrc S.lastLetter S.firstLetter (legalSeams S))
      (erTgt S.lastLetter S.firstLetter (legalSeams S))) :
    (periodicLetters S.lastLetter).card+(periodicLetters S.firstLetter).card≤
      (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).card ↔
      4≤Module.finrank ℚ (BDH1 (ofSubst S)) :=
  ofSubst_cycle_iff' S (primitive_full_word S hprim)
    (incidence_cochain_injective S hdet) hconn

theorem eventualRange_of_dimension (hβ : 1<S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
    (hdet : (wordMatrix S.σ).det≠0)
    (hconn : Connected (erSrc S.lastLetter S.firstLetter (legalSeams S))
      (erTgt S.lastLetter S.firstLetter (legalSeams S)))
    (hdim : 4≤Module.finrank ℚ (BDH1 (ofSubst S))) : EventualRange S :=
  eventualRange_of_cycle S hβ hprim
    ((cycle_iff_dimension S hprim hdet hconn).mpr hdim)

/-- Rank-nullity for a finite graph without assuming connectivity
or even a nonempty vertex type. The zeroth Betti number is not
silently replaced by one. -/
theorem graph_euler {V E : Type*} [Fintype V] [Fintype E] (s t : E→V) :
    Module.finrank ℚ (H1 s t)+Fintype.card V =
      Fintype.card E+Module.finrank ℚ (LinearMap.ker (coboundary s t)) := by
  have hr := LinearMap.finrank_range_add_finrank_ker (coboundary s t)
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (coboundary s t))
  rw [Module.finrank_fintype_fun_eq_card] at hr hq
  change Module.finrank ℚ ((E→ℚ) ⧸ LinearMap.range (coboundary s t))+_ = _
  omega

/-- Cancel the actual eventual graph Betti numbers in the general
relative BD identity. The two graphs have the same vertex and edge
counts by the existing summand-swapping source equivalences. -/
theorem model_dimension_euler {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
    (hdet : (wordMatrix S.σ).det≠0) :
    Module.finrank ℚ (BDH1 (ofSubst S)) +
      ((periodicLetters S.lastLetter).card+(periodicLetters S.firstLetter).card) =
      4+(eventualEdges S.lastLetter S.firstLetter (legalSeams S)).card := by
  classical
  let D := ofSubst S
  let vEquiv : ERVertex D.last D.first ≃ ↥(EvV (flapHom D)) :=
    ⟨(toEv D).fV,(ofEv D).fV,(by intro v;cases v <;> rfl),
      (by rintro ⟨v,hv⟩;cases v <;> rfl)⟩
  let eEquiv : EREdge D.last D.first D.L ≃ ↥(EvE (flapHom D)) :=
    ⟨(toEv D).fE,(ofEv D).fE,(fun _=>rfl),(fun _=>rfl)⟩
  have hv := Fintype.card_congr vEquiv
  have he := Fintype.card_congr eEquiv
  have hgraph := graph_euler (erSrcBD D) (erTgtBD D)
  rw [← hv,← he] at hgraph
  simp only [Fintype.card_sum,Fintype.card_coe] at hgraph
  change betti₁ER D + ((periodicLetters S.lastLetter).card+
    (periodicLetters S.firstLetter).card) =
      (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).card+betti₀ER D at hgraph
  have hrel := finrank_BDH1_ER D (ofSubst_connected S (primitive_full_word S hprim))
  rw [finrank_eventualRange_incT D (incidence_cochain_injective S hdet),Fintype.card_fin] at hrel
  change Module.finrank ℚ (BDH1 D)+_ = _
  omega

/-- The four-dimensionality threshold does not need connected ER.
Only the connected ordinary BD complex (derived from primitivity)
and injective actual incidence are used. -/
theorem cycle_iff_dimension_general {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
    (hdet : (wordMatrix S.σ).det≠0) :
    (periodicLetters S.lastLetter).card+(periodicLetters S.firstLetter).card≤
      (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).card ↔
      4≤Module.finrank ℚ (BDH1 (ofSubst S)) := by
  have h := model_dimension_euler S hprim hdet
  omega

theorem eventualRange_of_dimension_general (hβ : 1<S.β) {e : ℕ}
    (hprim : ∀ a c, ∃ t, (a,t)∈S.supertile c e)
    (hdet : (wordMatrix S.σ).det≠0)
    (hdim : 4≤Module.finrank ℚ (BDH1 (ofSubst S))) : EventualRange S :=
  eventualRange_of_cycle S hβ hprim
    ((cycle_iff_dimension_general S hprim hdet).mpr hdim)

/-- Finite graph control only: both projections can be exact while
the graph has a single edge and no cycle. This is not a claimed
primitive Pisot substitution witness. -/
theorem projection_not_cycle_control :
    let f : Fin 3→Fin 3 := fun _=>0
    let L : Finset (Fin 3 × Fin 3) := {(0,0)}
    let E := eventualEdges f f L
    E.image Prod.fst=periodicLetters f ∧
      E.image Prod.snd=periodicLetters f ∧
      ¬((periodicLetters f).card+(periodicLetters f).card≤E.card) := by
  decide

end Psc.C4EventualRangeProjections
