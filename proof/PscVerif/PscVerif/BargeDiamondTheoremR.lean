/-
# The Barge–Diamond model and Theorem R's eventual range

Step 4 of `docs/c4-rank-two-research-path-and-foundations-2026-11-30.md` §7.

**Isomorphic graphs.** Mutually inverse graph morphisms give equal `β₁`
(`finrank_H1_eq_of_iso`), and a morphism onto the vertices carries connectivity forward
(`GHom.connected`).

**The bridge.** For ternary data `D`, the model's eventual subgraph `ER` of the flap graph is
isomorphic to Theorem R's eventual-range graph on `(D.last, D.first, D.L)` with its two vertex
tags swapped: the end of `b` is the left vertex `b`, the start of `a` the right vertex `a`
(`mem_evV_inl`, `mem_evV_inr`, `mem_evE_iff_eventual`, `toEv`, `ofEv`, `betti₁ER_eq`). A flap is
periodic exactly when both its letters are.

**Step 4.**
* `cycle_iff_four_le_finrank_BDH1`: with a connected complex, injective `Mᵀ` and a connected
  eventual-range graph, the cycle bound `|L| + |R| ≤ |E|` holds iff `dim BDH1 ≥ 4`.
* `eventualRange_cycle_iff`, `four_le_finrank_BDH1`: the same for a length substitution `S`
  presented by `D` (same images, language `legalSeams S`), so the `cycle` field of
  `EventualRange S` is equivalent to `dim BDH1 ≥ 4`, and holds on Theorem R's residue.

The presentation `D` of `S` (closure of `legalSeams S` under interior and flap pairs), the
connectivity hypotheses and the Čech identification (layer H4) are not derived here.
-/
import PscVerif.BargeDiamondEventual
import PscVerif.PeriodicPartnerHullTheoremR

namespace Psc.BDCohomology

open Module Function Psc.GraphCohomology Psc.PeriodicPartnerFixedPointParity

/-! ## Isomorphic graphs -/

section Iso

variable {V E V' E' : Type*} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
  {s t : E → V} {s' t' : E' → V'}

omit [Fintype V] [Fintype E] in
theorem GHom.pull₁_eq_id (f : GHom s t s t) (hE : ∀ e, f.fE e = e) :
    f.pull₁ = LinearMap.id := by
  apply Submodule.linearMap_qext
  refine LinearMap.ext fun φ => congrArg Submodule.Quotient.mk (funext fun e => ?_)
  change φ (f.fE e) = φ e
  rw [hE]

omit [Fintype V] [Fintype E] [Fintype V'] [Fintype E'] in
/-- Mutually inverse graph morphisms give equal first Betti numbers. -/
theorem finrank_H1_eq_of_iso (f : GHom s t s' t') (g : GHom s' t' s t)
    (hgf : ∀ e, g.fE (f.fE e) = e) (hfg : ∀ e, f.fE (g.fE e) = e) :
    finrank ℚ (H1 s t) = finrank ℚ (H1 s' t') := by
  refine LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap g.pull₁ f.pull₁ ?_ ?_)
  · rw [← GHom.pull₁_comp]; exact GHom.pull₁_eq_id _ hfg
  · rw [← GHom.pull₁_comp]; exact GHom.pull₁_eq_id _ hgf

omit [Fintype V] [Fintype E] [Fintype V'] [Fintype E'] in
/-- A morphism onto the vertices carries connectivity forward. -/
theorem GHom.connected (f : GHom s t s' t') (hf : Surjective f.fV) (hc : Connected s t) :
    Connected s' t' := by
  intro v' w'
  obtain ⟨v, rfl⟩ := hf v'
  obtain ⟨w, rfl⟩ := hf w'
  induction hc v w with
  | rel a b h =>
    obtain ⟨e, rfl, rfl⟩ := h
    exact .rel _ _ ⟨f.fE e, f.hs e, f.ht e⟩
  | refl => exact .refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

end Iso

/-! ## The model's `ER` is Theorem R's eventual-range graph -/

section Bridge

variable (D : Data (Fin 3))

theorem sumMap_iterate {β γ : Type*} (f : β → β) (g : γ → γ) (k : ℕ) :
    (Sum.map f g)^[k] = Sum.map f^[k] g^[k] := by
  induction k with
  | zero => funext x; cases x <;> rfl
  | succ k ih => rw [Function.iterate_succ, ih, Sum.map_comp_map]; rfl

theorem flapF_iterate (k : ℕ) (p : ↥D.L) :
    ((flapF D)^[k] p).1 = (D.last^[k] p.1.1, D.first^[k] p.1.2) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih]; rfl

private theorem periodic_iff {g : Fin 3 → Fin 3} {x : Fin 3} :
    (∃ k, 0 < k ∧ g^[k] x = x) ↔ x ∈ periodicLetters g := by
  rw [mem_periodicLetters, mem_periodicPts]; rfl

theorem mem_evV_inl (a : Fin 3) :
    (.inl a : BDVertex (Fin 3)) ∈ EvV (flapHom D) ↔ a ∈ periodicLetters D.first := by
  rw [mem_evV_iff, ← periodic_iff]
  simp [flapHom, sumMap_iterate]

theorem mem_evV_inr (b : Fin 3) :
    (.inr b : BDVertex (Fin 3)) ∈ EvV (flapHom D) ↔ b ∈ periodicLetters D.last := by
  rw [mem_evV_iff, ← periodic_iff]
  simp [flapHom, sumMap_iterate]

theorem mem_evE_iff_eventual (p : ↥D.L) :
    p ∈ EvE (flapHom D) ↔ p.1 ∈ eventualEdges D.last D.first D.L := by
  rw [mem_evE_iff, eventualEdges, Finset.mem_inter, Finset.mem_product]
  simp only [← periodic_iff, p.2, and_true]
  constructor
  · rintro ⟨k, hk, hp⟩
    have h : ((flapF D)^[k] p).1 = p.1 := congrArg Subtype.val hp
    rw [flapF_iterate] at h
    exact ⟨⟨k, hk, congrArg Prod.fst h⟩, ⟨k, hk, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨k, hk, hb⟩, ⟨m, hm, ha⟩⟩
    refine ⟨k * m, Nat.mul_pos hk hm, Subtype.ext ?_⟩
    change ((flapF D)^[k * m] p).1 = p.1
    rw [flapF_iterate]
    have hb' : IsPeriodicPt D.last (k * m) p.1.1 :=
      (show IsPeriodicPt D.last k p.1.1 from hb).mul_const m
    have ha' : IsPeriodicPt D.first (k * m) p.1.2 :=
      (show IsPeriodicPt D.first m p.1.2 from ha).const_mul k
    exact Prod.ext hb' ha'

/-- Theorem R's graph into the model's `ER`. -/
def toEv : GHom (erSrc D.last D.first D.L) (erTgt D.last D.first D.L)
    (erSrcBD D) (erTgtBD D) where
  fV v := match v with
    | .inl b => ⟨.inr b.1, (mem_evV_inr D _).mpr b.2⟩
    | .inr a => ⟨.inl a.1, (mem_evV_inl D _).mpr a.2⟩
  fE e := ⟨⟨e.1, (Finset.mem_inter.mp e.2).2⟩, (mem_evE_iff_eventual D _).mpr e.2⟩
  hs _ := rfl
  ht _ := rfl

/-- The model's `ER` into Theorem R's graph. -/
def ofEv :
    GHom (erSrcBD D) (erTgtBD D) (erSrc D.last D.first D.L) (erTgt D.last D.first D.L) where
  fV x := match x with
    | ⟨.inl a, h⟩ => .inr ⟨a, (mem_evV_inl D a).mp h⟩
    | ⟨.inr b, h⟩ => .inl ⟨b, (mem_evV_inr D b).mp h⟩
  fE x := ⟨x.1.1, (mem_evE_iff_eventual D x.1).mp x.2⟩
  hs _ := rfl
  ht _ := rfl

theorem ofEv_surjective : Surjective (ofEv D).fV := by
  rintro (⟨b, hb⟩ | ⟨a, ha⟩)
  · exact ⟨⟨.inr b, (mem_evV_inr D b).mpr hb⟩, rfl⟩
  · exact ⟨⟨.inl a, (mem_evV_inl D a).mpr ha⟩, rfl⟩

theorem toEv_surjective : Surjective (toEv D).fV := by
  rintro ⟨(a | b), h⟩
  · exact ⟨.inr ⟨a, (mem_evV_inl D a).mp h⟩, rfl⟩
  · exact ⟨.inl ⟨b, (mem_evV_inr D b).mp h⟩, rfl⟩

/-- `β₁` of the model's `ER` is `β₁` of Theorem R's eventual-range graph. -/
theorem betti₁ER_eq :
    betti₁ER D = finrank ℚ (H1 (erSrc D.last D.first D.L) (erTgt D.last D.first D.L)) :=
  finrank_H1_eq_of_iso (ofEv D) (toEv D) (fun _ => rfl) (fun _ => rfl)

/-- **Step 4.** For ternary data with a connected complex, injective incidence and connected
eventual-range graph, the cycle bound of Theorem R holds exactly when the model has dimension
at least four. -/
theorem cycle_iff_four_le_finrank_BDH1 (hc : Connected (bdSrc D) (bdTgt D))
    (hM : Function.Injective (incT D))
    (hER : Connected (erSrc D.last D.first D.L) (erTgt D.last D.first D.L)) :
    (periodicLetters D.last).card + (periodicLetters D.first).card ≤
        (eventualEdges D.last D.first D.L).card ↔
      4 ≤ finrank ℚ (BDH1 D) := by
  rw [cycle_iff_finrank_H1 _ _ _ hER, finrank_BDH1_eq D hc hM ((toEv D).connected
    (toEv_surjective D) hER), betti₁ER_eq, Fintype.card_fin]
  omega

end Bridge

/-! ## A presentation of a length substitution -/

section Presentation

open Psc.PeriodicPartnerHull Psc.PeriodicPartnerFixedPointHull

variable (D : Data (Fin 3)) (S : LengthSubst (Fin 3))

theorem last_eq (hσ : D.σ = S.σ) : D.last = S.lastLetter := by
  obtain ⟨σ, ne, L, interior, flap⟩ := D
  obtain ⟨σ', ne', ℓ, ℓ_pos, β, eigen⟩ := S
  subst hσ
  rfl

theorem first_eq (hσ : D.σ = S.σ) : D.first = S.firstLetter := by
  obtain ⟨σ, ne, L, interior, flap⟩ := D
  obtain ⟨σ', ne', ℓ, ℓ_pos, β, eigen⟩ := S
  subst hσ
  rfl

/-- **Step 4 for a length substitution.** If `D` presents `S` (same images, language the legal
seams), then under the hypotheses of H3 the `cycle` field of `EventualRange S` holds exactly when
the model has dimension at least four. -/
theorem eventualRange_cycle_iff (hσ : D.σ = S.σ) (hL : D.L = legalSeams S)
    (hc : Connected (bdSrc D) (bdTgt D)) (hM : Function.Injective (incT D))
    (hER : Connected (erSrc S.lastLetter S.firstLetter (legalSeams S))
      (erTgt S.lastLetter S.firstLetter (legalSeams S))) :
    (periodicLetters S.lastLetter).card + (periodicLetters S.firstLetter).card ≤
        (eventualEdges S.lastLetter S.firstLetter (legalSeams S)).card ↔
      4 ≤ finrank ℚ (BDH1 D) := by
  have h := cycle_iff_four_le_finrank_BDH1 D hc hM
    (by rwa [last_eq D S hσ, first_eq D S hσ, hL])
  rwa [last_eq D S hσ, first_eq D S hσ, hL] at h

/-- On Theorem R's residue the model has dimension at least four. -/
theorem four_le_finrank_BDH1 (hσ : D.σ = S.σ) (hL : D.L = legalSeams S)
    (hc : Connected (bdSrc D) (bdTgt D)) (hM : Function.Injective (incT D))
    (hER : Connected (erSrc S.lastLetter S.firstLetter (legalSeams S))
      (erTgt S.lastLetter S.firstLetter (legalSeams S)))
    (hR : EventualRange S) : 4 ≤ finrank ℚ (BDH1 D) :=
  (eventualRange_cycle_iff D S hσ hL hc hM hER).mp hR.cycle

end Presentation

end Psc.BDCohomology
