/- Candidate only; uses the existing graph model and the rebased hull geometry.
   Connectivity supplies vertex coverage. The final result is model-level only. -/
import HullSeamCycleDraft
import PscVerif.BargeDiamondConnected

namespace Psc.NonunitEventualRangeDraft
open Function Module Psc.GraphCohomology Psc.BDCohomology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerFixedPointHull Psc.PeriodicPartnerFixedPointParity
open Psc.PeriodicPartnerHull.HullSeamCycleDraft

/-- A connected graph cannot contain an isolated vertex if another vertex exists. -/
theorem incident_of_connected {V E : Type*} (src tgt : E → V)
    (hc : Connected src tgt) {x y : V} (hne : x ≠ y) :
    ∃ e, src e = x ∨ tgt e = x := by
  classical
  by_contra h
  have hs : ∀ e, src e ≠ x := fun e he => h ⟨e, Or.inl he⟩
  have ht : ∀ e, tgt e ≠ x := fun e he => h ⟨e, Or.inr he⟩
  have stable : ∀ a b, Relation.EqvGen (fun v w => ∃ e, src e = v ∧ tgt e = w) a b →
      (a = x ↔ b = x) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      obtain ⟨e, rfl, rfl⟩ := h
      exact iff_of_false (hs e) (ht e)
    | refl => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact hne ((stable x y (hc x y)).mp rfl).symm

/-- Each ternary endpoint map has a periodic letter, by the existing finite theorem. -/
theorem periodic_seed (g : Fin 3 → Fin 3) : g^[2] 0 ∈ periodicLetters g := by
  simp only [periodicLetters, mem_fixedLetters, Fintype.card_fin]
  exact Psc.PeriodicPartner.endpoint_period_six g 0

/-- Coverage of both sides follows from connectivity of the actual tagged ER graph. -/
theorem coverage_of_connected (last first : Fin 3 → Fin 3) (legal : Finset (Fin 3 × Fin 3))
    (hc : Connected (erSrc last first legal) (erTgt last first legal)) :
    (eventualEdges last first legal).image Prod.fst = periodicLetters last ∧
    (eventualEdges last first legal).image Prod.snd = periodicLetters first := by
  classical
  constructor
  · ext b
    constructor
    · intro h
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_product.mp (Finset.mem_inter.mp he).1).1
    · intro hb
      let x : ERVertex last first := .inl ⟨b, hb⟩
      let y : ERVertex last first := .inr ⟨first^[2] 0, periodic_seed first⟩
      have hxy : x ≠ y := by simp [x, y]
      obtain ⟨e, he | he⟩ := incident_of_connected _ _ hc hxy
      · have hval : e.1.1 = b := congrArg Subtype.val (Sum.inl.inj he)
        exact Finset.mem_image.mpr ⟨e.1, e.2, hval⟩
      · simp [erTgt, x] at he
  · ext a
    constructor
    · intro h
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_product.mp (Finset.mem_inter.mp he).1).2
    · intro ha
      let x : ERVertex last first := .inr ⟨a, ha⟩
      let y : ERVertex last first := .inl ⟨last^[2] 0, periodic_seed last⟩
      have hxy : x ≠ y := by simp [x, y]
      obtain ⟨e, he | he⟩ := incident_of_connected _ _ hc hxy
      · simp [erSrc, x] at he
      · have hval : e.1.2 = a := congrArg Subtype.val (Sum.inr.inj he)
        exact Finset.mem_image.mpr ⟨e.1, e.2, hval⟩

variable {S : LengthSubst (Fin 3)}

/-- No positive-cycle edge bound for a connected ER with the named twin and nonunit incidence. -/
theorem no_cycle_of_connected (hβ : 1 < S.β) (tw : Twin S)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hdet : 1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖)
    (hc : Connected (erSrc S.lastLetter S.firstLetter (legalSeams S))
      (erTgt S.lastLetter S.firstLetter (legalSeams S))) :
    ¬ ((periodicLetters S.lastLetter).card + (periodicLetters S.firstLetter).card ≤
      (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).card) := by
  intro hcycle
  obtain ⟨hl, hr⟩ := coverage_of_connected S.lastLetter S.firstLetter (legalSeams S) hc
  exact no_nonunit_residue_named_contracts hβ tw ⟨hl, hr, hcycle⟩ hM hdet

/-- In the connected eventual-range graph, the first Betti number is zero. -/
theorem er_betti_zero (hβ : 1 < S.β) (tw : Twin S)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hdet : 1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖)
    (hc : Connected (erSrc S.lastLetter S.firstLetter (legalSeams S))
      (erTgt S.lastLetter S.firstLetter (legalSeams S))) :
    finrank ℚ (H1 (erSrc S.lastLetter S.firstLetter (legalSeams S))
      (erTgt S.lastLetter S.firstLetter (legalSeams S))) = 0 := by
  have hn := no_cycle_of_connected hβ tw hM hdet hc
  have hiff := cycle_iff_finrank_H1 S.lastLetter S.firstLetter (legalSeams S) hc
  have hzero : ¬ 1 ≤ finrank ℚ (H1 (erSrc S.lastLetter S.firstLetter (legalSeams S))
      (erTgt S.lastLetter S.firstLetter (legalSeams S))) := fun h => hn (hiff.mpr h)
  omega

/-- Conditional H3 model conclusion. No identification with Čech cohomology is used.
    Injectivity of incT stays explicit until the incidence-to-linear-map binding is audited. -/
theorem model_dimension_three (hβ : 1 < S.β) (tw : Twin S)
    (hM : Irreducible (S.incidence.map (Nat.cast : ℕ → ℚ)).charpoly)
    (hdet : 1 < ‖((S.incidence.map (Nat.cast : ℕ → ℚ)).det : ℂ)‖)
    (hfull : ∃ k c, ∀ a, a ∈ S.iterWord k c)
    (hinj : Injective (incT (ofSubst S)))
    (hc : Connected (erSrc S.lastLetter S.firstLetter (legalSeams S))
      (erTgt S.lastLetter S.firstLetter (legalSeams S))) :
    finrank ℚ (BDH1 (ofSubst S)) = 3 := by
  let D := ofSubst S
  have hl : D.last = S.lastLetter := last_eq D S rfl
  have hf : D.first = S.firstLetter := first_eq D S rfl
  have he : D.L = legalSeams S := rfl
  have hcD : Connected (erSrc D.last D.first D.L) (erTgt D.last D.first D.L) := by
    rw [hl, hf, he]; exact hc
  have hz : betti₁ER D = 0 := by
    rw [betti₁ER_eq, hl, hf, he]
    exact er_betti_zero hβ tw hM hdet hc
  have hdim := finrank_BDH1_eq D (ofSubst_connected S hfull) hinj
    ((toEv D).connected (toEv_surjective D) hcD)
  simpa [hz] using hdim

end Psc.NonunitEventualRangeDraft
