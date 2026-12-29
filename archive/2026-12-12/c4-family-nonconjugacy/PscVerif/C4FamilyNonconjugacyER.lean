import PscVerif.BargeDiamondConnected
import PscVerif.C4ParameterFamilyWords
import Mathlib.Tactic.FinCases

/-!
# Eventual-range cohomology ranks for the literal family and both greedy comparators

The finite Barge--Diamond model is evaluated here for the actual ordered words.
No bounded word-prefix scan is needed: all periodic endpoint pairs in the
models are legal by finitely many interior and flap witnesses. The theorem
applies in particular to `ofSubst S`, whose legal seams are defined by actual
placed supertiles, independently of any surplus nonperiodic seam data.
The identification of the comparator words with the greedy beta expansions
and the topological consequences require separate arguments.
-/
namespace Psc.C4FamilyNonconjugacyER

open Function Module Psc.GraphCohomology Psc.BDCohomology
open Psc.ParameterFamilyRows (substitution)
open Psc.ParameterFamilyWords (ones)
open Psc.PeriodicPartnerHull

set_option autoImplicit false
set_option linter.unusedSectionVars false

private def Returnable {α : Type*} (f : α → α) (a : α) : Prop :=
  ∃ n, 0 < n ∧ f^[n] a = a

private theorem periodic_of_table {α : Type*} [DecidableEq α]
    (f : α → α) (s : Finset α) (N : ℕ) (hN : 0 < N)
    (hi : f^[N] ∘ f^[N] = f^[N])
    (hr : ∀ a, (∃ b, f^[N] b = a) ↔ a ∈ s) :
    ∀ a, Returnable f a ↔ a ∈ s := by
  intro a
  exact (mem_range_iterate_iff f hN hi a).symm.trans (hr a)

section General

variable {α : Type*} [Fintype α] [DecidableEq α] (D : Data α)

/-- The labels of the actual periodic legal flaps, with no artificially
retained edges or vertices. -/
def eventualPairs : Set (α × α) :=
  {p | ∃ q : ↥D.L, q.1 = p ∧ q ∈ EvE (flapHom D)}

private theorem evV_start (a : α) :
    (.inl a : BDVertex α) ∈ EvV (flapHom D) ↔ Returnable D.first a := by
  rw [mem_evV_iff]
  simp [flapHom, sumMap_iterate, Returnable]

private theorem evV_end (a : α) :
    (.inr a : BDVertex α) ∈ EvV (flapHom D) ↔ Returnable D.last a := by
  rw [mem_evV_iff]
  simp [flapHom, sumMap_iterate, Returnable]

private theorem flap_iterate (n : ℕ) (p : ↥D.L) :
    ((flapF D)^[n] p).1 = (D.last^[n] p.1.1, D.first^[n] p.1.2) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih]; rfl

private theorem evE_pair (p : ↥D.L) : p ∈ EvE (flapHom D) ↔
    Returnable D.last p.1.1 ∧ Returnable D.first p.1.2 := by
  rw [mem_evE_iff]
  constructor
  · rintro ⟨k, hk, hp⟩
    have h : ((flapF D)^[k] p).1 = p.1 := congrArg Subtype.val hp
    rw [flap_iterate] at h
    exact ⟨⟨k, hk, congrArg Prod.fst h⟩, ⟨k, hk, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨k, hk, hb⟩, ⟨m, hm, ha⟩⟩
    refine ⟨k * m, Nat.mul_pos hk hm, Subtype.ext ?_⟩
    change ((flapF D)^[k * m] p).1 = p.1
    rw [flap_iterate]
    have hb' : IsPeriodicPt D.last (k * m) p.1.1 :=
      (show IsPeriodicPt D.last k p.1.1 from hb).mul_const m
    have ha' : IsPeriodicPt D.first (k * m) p.1.2 :=
      (show IsPeriodicPt D.first m p.1.2 from ha).const_mul k
    exact Prod.ext hb' ha'

variable (L R : Finset α)
    (hL : ∀ a, Returnable D.last a ↔ a ∈ L)
    (hR : ∀ a, Returnable D.first a ↔ a ∈ R)
    (hfull : ∀ b ∈ L, ∀ a ∈ R, (b, a) ∈ D.L)

private def vertexEquiv : (↥L ⊕ ↥R) ≃ EvV (flapHom D) where
  toFun
    | .inl b => ⟨.inr b.1, (evV_end D b.1).mpr ((hL b.1).mpr b.2)⟩
    | .inr a => ⟨.inl a.1, (evV_start D a.1).mpr ((hR a.1).mpr a.2)⟩
  invFun
    | ⟨.inl a, ha⟩ => .inr ⟨a, (hR a).mp ((evV_start D a).mp ha)⟩
    | ⟨.inr b, hb⟩ => .inl ⟨b, (hL b).mp ((evV_end D b).mp hb)⟩
  left_inv := by intro v; cases v <;> rfl
  right_inv := by rintro ⟨a | b, h⟩ <;> rfl

private def edgeEquiv : (↥L × ↥R) ≃ EvE (flapHom D) where
  toFun p := ⟨⟨(p.1.1, p.2.1), hfull _ p.1.2 _ p.2.2⟩,
    (evE_pair D _).mpr ⟨(hL _).mpr p.1.2, (hR _).mpr p.2.2⟩⟩
  invFun p := (⟨p.1.1.1, (hL _).mp ((evE_pair D _).mp p.2).1⟩,
    ⟨p.1.1.2, (hR _).mp ((evE_pair D _).mp p.2).2⟩)
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl

private theorem bipartiteConnected [Nonempty ↥L] [Nonempty ↥R] :
    Connected (fun p : ↥L × ↥R => (Sum.inl p.1 : ↥L ⊕ ↥R))
      (fun p : ↥L × ↥R => (Sum.inr p.2 : ↥L ⊕ ↥R)) := by
  obtain ⟨l₀⟩ := ‹Nonempty ↥L›
  obtain ⟨r₀⟩ := ‹Nonempty ↥R›
  let Adj : (↥L ⊕ ↥R) → (↥L ⊕ ↥R) → Prop := fun u v =>
    ∃ p : ↥L × ↥R, Sum.inl p.1 = u ∧ Sum.inr p.2 = v
  have edge (l : ↥L) (r : ↥R) : Relation.EqvGen Adj (.inl l) (.inr r) :=
    .rel _ _ ⟨(l, r), rfl, rfl⟩
  have hub : ∀ v, Relation.EqvGen Adj (.inl l₀) v := by
    intro v
    rcases v with l | r
    · exact (edge l₀ r₀).trans _ _ _ (edge l r₀).symm
    · exact edge l₀ r
  exact fun v w => (hub v).symm.trans _ _ _ (hub w)

include hL hR hfull

private theorem eventualPairs_complete :
    eventualPairs D = {p | p.1 ∈ L ∧ p.2 ∈ R} := by
  ext p
  simp only [eventualPairs, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, rfl, hq⟩
    have hp := (evE_pair D q).mp hq
    exact ⟨(hL _).mp hp.1, (hR _).mp hp.2⟩
  · intro hp
    refine ⟨⟨p, hfull _ hp.1 _ hp.2⟩, rfl, ?_⟩
    exact (evE_pair D _).mpr ⟨(hL _).mpr hp.1, (hR _).mpr hp.2⟩

/-- Every periodic left/right endpoint pair is an actual legal seam. The
resulting ER is a complete bipartite graph, with its true vertex count. -/
private theorem completeER_connected [Nonempty ↥L] [Nonempty ↥R] :
    Connected (erSrcBD D) (erTgtBD D) := by
  let gh : GHom (fun p : ↥L × ↥R => (Sum.inl p.1 : ↥L ⊕ ↥R))
      (fun p : ↥L × ↥R => (Sum.inr p.2 : ↥L ⊕ ↥R)) (erSrcBD D) (erTgtBD D) :=
    ⟨vertexEquiv D L R hL hR, edgeEquiv D L R hL hR hfull,
      fun _ => rfl, fun _ => rfl⟩
  exact gh.connected (vertexEquiv D L R hL hR).surjective
    (bipartiteConnected L R)

private theorem completeER_betti [Nonempty α] [Nonempty ↥L] [Nonempty ↥R] :
    betti₁ER D + (L.card + R.card) = L.card * R.card + 1 := by
  have h := finrank_H1 (completeER_connected D L R hL hR hfull)
  have hv := Fintype.card_congr (vertexEquiv D L R hL hR)
  have he := Fintype.card_congr (edgeEquiv D L R hL hR hfull)
  rw [← hv, ← he, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_coe] at h
  exact h

omit hL hR hfull in
/-- A legal star towards the hub connects the full tile-and-flap complex,
even when some labelled endpoints are not periodic. -/
private theorem complex_connected_from_star (hub : α)
    (hstar : ∀ a, a = hub ∨ (a, hub) ∈ D.L) :
    Connected (bdSrc D) (bdTgt D) := by
  have starts (a : α) : Linked D (.inl a) (.inl hub) := by
    rcases hstar a with h | h
    · subst a
      exact .refl _
    · exact seam_linked D h
  have linked (v : BDVertex α) : Linked D v (.inl hub) := by
    rcases v with a | a
    · exact starts a
    · exact (tile_linked D a).symm.trans _ _ _ (starts a)
  exact fun v w => (linked v).trans _ _ _ (linked w).symm

end General

section Literal

private def literalFirst : Fin 3 → Fin 3 := ![1,0,0]
private def literalLast : Fin 3 → Fin 3 := ![1,2,1]
def literalEnds : Finset (Fin 3) := {1,2}
def literalStarts : Finset (Fin 3) := {0,1}

private theorem literalFirst_periodic : ∀ a, Returnable literalFirst a ↔ a ∈ literalStarts :=
  periodic_of_table literalFirst literalStarts 2 (by decide) (by decide) (by decide)
private theorem literalLast_periodic : ∀ a, Returnable literalLast a ↔ a ∈ literalEnds :=
  periodic_of_table literalLast literalEnds 2 (by decide) (by decide) (by decide)

variable (D : Data (Fin 3)) (k : ℕ) (hσ : D.σ = substitution k)

include hσ

private theorem literal_first : D.first = literalFirst := by
  funext a
  fin_cases a <;> simp [Data.first, hσ, substitution, literalFirst, ones]
private theorem literal_last : D.last = literalLast := by
  funext a
  fin_cases a <;> simp [Data.last, hσ, substitution, literalLast, ones]

private theorem literal_complete :
    ∀ b ∈ literalEnds, ∀ a ∈ literalStarts, (b,a) ∈ D.L := by
  have hf := literal_first D k hσ
  have hl := literal_last D k hσ
  have flap (p : Fin 3 × Fin 3) (hp : p ∈ D.L) :
      (literalLast p.1, literalFirst p.2) ∈ D.L := by
    rw [← hf, ← hl]
    exact D.flap p hp
  have h00 := D.interior 2 (0,0) (by simp [hσ, substitution, pairs])
  have h01 := D.interior 2 (0,1) (by simp [hσ, substitution, pairs])
  have h11 : ((1,1) : Fin 3 × Fin 3) ∈ D.L := flap (0,0) h00
  have h10 : ((1,0) : Fin 3 × Fin 3) ∈ D.L := flap (0,1) h01
  have h20 : ((2,0) : Fin 3 × Fin 3) ∈ D.L := flap (1,1) h11
  have h21 : ((2,1) : Fin 3 × Fin 3) ∈ D.L := flap (1,0) h10
  intro b hb a ha
  fin_cases b <;> fin_cases a <;> simp_all [literalEnds, literalStarts]

private theorem literal_incT_injective : Injective (incT D) := by
  intro f g h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  change ((D.σ 0).map f).sum = ((D.σ 0).map g).sum at h0
  change ((D.σ 1).map f).sum = ((D.σ 1).map g).sum at h1
  change ((D.σ 2).map f).sum = ((D.σ 2).map g).sum at h2
  rw [hσ] at h0 h1 h2
  simp [substitution, ones] at h0 h1 h2
  rw [h0] at h1 h2
  have hzero : f 0 = g 0 := by linarith
  rw [hzero] at h1
  funext a
  fin_cases a
  · exact hzero
  · exact h0
  · change f 2 = g 2
    linarith

private instance : Nonempty ↥literalEnds := ⟨⟨1, by decide⟩⟩
private instance : Nonempty ↥literalStarts := ⟨⟨0, by decide⟩⟩

/-- The eventual flaps of any model with the literal words are precisely
the legal periodic endpoint rectangle. -/
theorem literal_eventual_pair (p : ↥D.L) :
    p ∈ EvE (flapHom D) ↔
      p.1.1 ∈ literalEnds ∧ p.1.2 ∈ literalStarts := by
  rw [evE_pair, literal_first D k hσ, literal_last D k hσ]
  exact and_congr (literalLast_periodic _) (literalFirst_periodic _)

/-- Exact literal eventual edge labels, not just a cardinality or cycle bound. -/
theorem literal_eventual_pairs :
    eventualPairs D = ↑({(1,0),(1,1),(2,0),(2,1)} : Finset (Fin 3 × Fin 3)) := by
  have hL : ∀ a, Returnable D.last a ↔ a ∈ literalEnds := by
    rw [literal_last D k hσ]; exact literalLast_periodic
  have hR : ∀ a, Returnable D.first a ↔ a ∈ literalStarts := by
    rw [literal_first D k hσ]; exact literalFirst_periodic
  rw [eventualPairs_complete D literalEnds literalStarts hL hR (literal_complete D k hσ)]
  ext p
  rcases p with ⟨b,a⟩
  change (b ∈ literalEnds ∧ a ∈ literalStarts) ↔
    (b,a) ∈ ({(1,0),(1,1),(2,0),(2,1)} : Finset (Fin 3 × Fin 3))
  fin_cases b <;> fin_cases a <;> decide

/-- The literal family has one independent eventual-range cycle. -/
theorem literal_betti : betti₁ER D = 1 := by
  have hL : ∀ a, Returnable D.last a ↔ a ∈ literalEnds := by
    rw [literal_last D k hσ]; exact literalLast_periodic
  have hR : ∀ a, Returnable D.first a ↔ a ∈ literalStarts := by
    rw [literal_first D k hσ]; exact literalFirst_periodic
  have h := completeER_betti D literalEnds literalStarts hL hR (literal_complete D k hσ)
  change betti₁ER D + (2 + 2) = 2*2 + 1 at h
  omega

/-- H3 rank four for the literal ordered words (the same words at every
positive parameter). This rank statement is about the finite BD model. -/
theorem literal_model_rank : finrank ℚ (BDH1 D) = 4 := by
  have hL : ∀ a, Returnable D.last a ↔ a ∈ literalEnds := by
    rw [literal_last D k hσ]; exact literalLast_periodic
  have hR : ∀ a, Returnable D.first a ↔ a ∈ literalStarts := by
    rw [literal_first D k hσ]; exact literalFirst_periodic
  have hc := complex_connected_from_star D 0 (by
    intro a; fin_cases a
    · exact Or.inl rfl
    · exact Or.inr (literal_complete D k hσ _ (by decide) _ (by decide))
    · exact Or.inr (literal_complete D k hσ _ (by decide) _ (by decide)))
  rw [finrank_BDH1_eq D hc (literal_incT_injective D k hσ)
    (completeER_connected D literalEnds literalStarts hL hR (literal_complete D k hσ)),
    literal_betti D k hσ, Fintype.card_fin]

end Literal

section ComparatorThree

/-- The three-letter companion is the greedy comparator only for k ≥ 2. -/
def betaThree (k : ℕ) (a : Fin 3) : List (Fin 3) :=
  if a = 0 then List.replicate k 0 ++ [1]
  else if a = 1 then [0,0,2] else [0,0]

private def threeFirst : Fin 3 → Fin 3 := fun _ => 0
private def threeLast : Fin 3 → Fin 3 := ![1,2,0]
def threeEnds : Finset (Fin 3) := Finset.univ
def threeStarts : Finset (Fin 3) := {0}
private theorem threeFirst_periodic : ∀ a, Returnable threeFirst a ↔ a ∈ threeStarts :=
  periodic_of_table threeFirst threeStarts 1 (by decide) (by decide) (by decide)
private theorem threeLast_periodic : ∀ a, Returnable threeLast a ↔ a ∈ threeEnds :=
  periodic_of_table threeLast threeEnds 3 (by decide) (by decide) (by decide)

variable (D : Data (Fin 3)) (k : ℕ) (hk : 1 ≤ k) (hσ : D.σ = betaThree k)

include hk hσ

private theorem three_first : D.first = threeFirst := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  funext a; fin_cases a <;> simp [Data.first, hσ, betaThree, threeFirst]
private theorem three_last : D.last = threeLast := by
  funext a; fin_cases a <;> simp [Data.last, hσ, betaThree, threeLast]

private theorem three_complete :
    ∀ b ∈ threeEnds, ∀ a ∈ threeStarts, (b,a) ∈ D.L := by
  have hf := three_first D k hk hσ
  have hl := three_last D k hk hσ
  have flap (p : Fin 3 × Fin 3) (hp : p ∈ D.L) :
      (threeLast p.1, threeFirst p.2) ∈ D.L := by
    rw [← hf, ← hl]
    exact D.flap p hp
  have h00 := D.interior 1 (0,0) (by simp [hσ, betaThree, pairs])
  have h10 : ((1,0) : Fin 3 × Fin 3) ∈ D.L := flap (0,0) h00
  have h20 : ((2,0) : Fin 3 × Fin 3) ∈ D.L := flap (1,0) h10
  intro b hb a ha
  fin_cases b <;> fin_cases a <;> simp_all [threeEnds, threeStarts]

private theorem three_incT_injective : Injective (incT D) := by
  intro f g h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  change ((D.σ 0).map f).sum = ((D.σ 0).map g).sum at h0
  change ((D.σ 1).map f).sum = ((D.σ 1).map g).sum at h1
  change ((D.σ 2).map f).sum = ((D.σ 2).map g).sum at h2
  rw [hσ] at h0 h1 h2
  simp [betaThree] at h0 h1 h2
  have he : f 0 = g 0 := by linarith
  rw [he] at h0 h1
  funext a
  fin_cases a
  · exact he
  · change f 1 = g 1
    linarith
  · change f 2 = g 2
    linarith

private instance : Nonempty ↥threeEnds := ⟨⟨0, by decide⟩⟩
private instance : Nonempty ↥threeStarts := ⟨⟨0, by decide⟩⟩

theorem three_eventual_pair (p : ↥D.L) :
    p ∈ EvE (flapHom D) ↔ p.1.1 ∈ threeEnds ∧ p.1.2 ∈ threeStarts := by
  rw [evE_pair, three_first D k hk hσ, three_last D k hk hσ]
  exact and_congr (threeLast_periodic _) (threeFirst_periodic _)

/-- Exact eventual edge labels of the three-letter companion. -/
theorem three_eventual_pairs :
    eventualPairs D = ↑({(0,0),(1,0),(2,0)} : Finset (Fin 3 × Fin 3)) := by
  have hL : ∀ a, Returnable D.last a ↔ a ∈ threeEnds := by
    rw [three_last D k hk hσ]; exact threeLast_periodic
  have hR : ∀ a, Returnable D.first a ↔ a ∈ threeStarts := by
    rw [three_first D k hk hσ]; exact threeFirst_periodic
  rw [eventualPairs_complete D threeEnds threeStarts hL hR (three_complete D k hk hσ)]
  ext p
  rcases p with ⟨b,a⟩
  change (b ∈ threeEnds ∧ a ∈ threeStarts) ↔
    (b,a) ∈ ({(0,0),(1,0),(2,0)} : Finset (Fin 3 × Fin 3))
  fin_cases b <;> fin_cases a <;> decide

theorem three_betti : betti₁ER D = 0 := by
  have hL : ∀ a, Returnable D.last a ↔ a ∈ threeEnds := by
    rw [three_last D k hk hσ]; exact threeLast_periodic
  have hR : ∀ a, Returnable D.first a ↔ a ∈ threeStarts := by
    rw [three_first D k hk hσ]; exact threeFirst_periodic
  have h := completeER_betti D threeEnds threeStarts hL hR (three_complete D k hk hσ)
  change betti₁ER D + (3 + 1) = 3*1 + 1 at h
  omega

/-- The three-letter comparator's full BD rank is three. The hσ and
positivity premise do not assert greedy behavior at k = 1. -/
theorem three_model_rank : finrank ℚ (BDH1 D) = 3 := by
  have hL : ∀ a, Returnable D.last a ↔ a ∈ threeEnds := by
    rw [three_last D k hk hσ]; exact threeLast_periodic
  have hR : ∀ a, Returnable D.first a ↔ a ∈ threeStarts := by
    rw [three_first D k hk hσ]; exact threeFirst_periodic
  have hc := complex_connected_from_star D 0 (by
    intro a
    exact Or.inr (three_complete D k hk hσ a (by simp [threeEnds]) 0 (by decide)))
  rw [finrank_BDH1_eq D hc (three_incT_injective D k hk hσ)
    (completeER_connected D threeEnds threeStarts hL hR (three_complete D k hk hσ)),
    three_betti D k hk hσ, Fintype.card_fin]

end ComparatorThree

section ComparatorFive

/-- Exceptional canonical comparator for greedy digits 20102. -/
def betaFive (a : Fin 5) : List (Fin 5) :=
  if a = 0 then [0,0,1]
  else if a = 1 then [2]
  else if a = 2 then [0,3]
  else if a = 3 then [4]
  else [0,0]

private def fiveFirst : Fin 5 → Fin 5 := ![0,2,0,4,0]
private def fiveLast : Fin 5 → Fin 5 := ![1,2,3,4,0]
def fiveEnds : Finset (Fin 5) := Finset.univ
def fiveStarts : Finset (Fin 5) := {0}
private theorem fiveFirst_periodic : ∀ a, Returnable fiveFirst a ↔ a ∈ fiveStarts :=
  periodic_of_table fiveFirst fiveStarts 2 (by decide) (by decide) (by decide)
private theorem fiveLast_periodic : ∀ a, Returnable fiveLast a ↔ a ∈ fiveEnds :=
  periodic_of_table fiveLast fiveEnds 5 (by decide) (by decide) (by decide)

variable (D : Data (Fin 5)) (hσ : D.σ = betaFive)

include hσ

private theorem five_first : D.first = fiveFirst := by
  funext a; fin_cases a <;> simp [Data.first, hσ, betaFive, fiveFirst]
private theorem five_last : D.last = fiveLast := by
  funext a; fin_cases a <;> simp [Data.last, hσ, betaFive, fiveLast]

private theorem five_complete :
    ∀ b ∈ fiveEnds, ∀ a ∈ fiveStarts, (b,a) ∈ D.L := by
  have hf := five_first D hσ
  have hl := five_last D hσ
  have flap (p : Fin 5 × Fin 5) (hp : p ∈ D.L) :
      (fiveLast p.1, fiveFirst p.2) ∈ D.L := by
    rw [← hf, ← hl]
    exact D.flap p hp
  have h00 := D.interior 0 (0,0) (by simp [hσ, betaFive, pairs])
  have h10 : ((1,0) : Fin 5 × Fin 5) ∈ D.L := flap (0,0) h00
  have h20 : ((2,0) : Fin 5 × Fin 5) ∈ D.L := flap (1,0) h10
  have h30 : ((3,0) : Fin 5 × Fin 5) ∈ D.L := flap (2,0) h20
  have h40 : ((4,0) : Fin 5 × Fin 5) ∈ D.L := flap (3,0) h30
  intro b hb a ha
  fin_cases b <;> fin_cases a <;> simp_all [fiveEnds, fiveStarts]

private theorem five_incT_injective : Injective (incT D) := by
  intro f g h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  change ((D.σ 0).map f).sum = ((D.σ 0).map g).sum at h0
  change ((D.σ 1).map f).sum = ((D.σ 1).map g).sum at h1
  change ((D.σ 2).map f).sum = ((D.σ 2).map g).sum at h2
  change ((D.σ 3).map f).sum = ((D.σ 3).map g).sum at h3
  change ((D.σ 4).map f).sum = ((D.σ 4).map g).sum at h4
  simp [hσ, betaFive] at h0 h1 h2 h3 h4
  funext a
  fin_cases a
  · change f 0 = g 0
    linarith
  · change f 1 = g 1
    linarith
  · exact h1
  · change f 3 = g 3
    linarith
  · exact h3

private instance : Nonempty ↥fiveEnds := ⟨⟨0, by decide⟩⟩
private instance : Nonempty ↥fiveStarts := ⟨⟨0, by decide⟩⟩

theorem five_eventual_pair (p : ↥D.L) :
    p ∈ EvE (flapHom D) ↔ p.1.1 ∈ fiveEnds ∧ p.1.2 ∈ fiveStarts := by
  rw [evE_pair, five_first D hσ, five_last D hσ]
  exact and_congr (fiveLast_periodic _) (fiveFirst_periodic _)

/-- Exact eventual edge labels of the exceptional five-letter companion. -/
theorem five_eventual_pairs :
    eventualPairs D = ↑({(0,0),(1,0),(2,0),(3,0),(4,0)} : Finset (Fin 5 × Fin 5)) := by
  have hL : ∀ a, Returnable D.last a ↔ a ∈ fiveEnds := by
    rw [five_last D hσ]; exact fiveLast_periodic
  have hR : ∀ a, Returnable D.first a ↔ a ∈ fiveStarts := by
    rw [five_first D hσ]; exact fiveFirst_periodic
  rw [eventualPairs_complete D fiveEnds fiveStarts hL hR (five_complete D hσ)]
  ext p
  rcases p with ⟨b,a⟩
  change (b ∈ fiveEnds ∧ a ∈ fiveStarts) ↔
    (b,a) ∈ ({(0,0),(1,0),(2,0),(3,0),(4,0)} : Finset (Fin 5 × Fin 5))
  fin_cases b <;> fin_cases a <;> decide

theorem five_betti : betti₁ER D = 0 := by
  have hL : ∀ a, Returnable D.last a ↔ a ∈ fiveEnds := by
    rw [five_last D hσ]; exact fiveLast_periodic
  have hR : ∀ a, Returnable D.first a ↔ a ∈ fiveStarts := by
    rw [five_first D hσ]; exact fiveFirst_periodic
  have h := completeER_betti D fiveEnds fiveStarts hL hR (five_complete D hσ)
  change betti₁ER D + (5 + 1) = 5*1 + 1 at h
  omega

/-- Exceptional five-letter companion has rank five, not three. -/
theorem five_model_rank : finrank ℚ (BDH1 D) = 5 := by
  have hL : ∀ a, Returnable D.last a ↔ a ∈ fiveEnds := by
    rw [five_last D hσ]; exact fiveLast_periodic
  have hR : ∀ a, Returnable D.first a ↔ a ∈ fiveStarts := by
    rw [five_first D hσ]; exact fiveFirst_periodic
  have hc := complex_connected_from_star D 0 (by
    intro a
    exact Or.inr (five_complete D hσ a (by simp [fiveEnds]) 0 (by decide)))
  rw [finrank_BDH1_eq D hc (five_incT_injective D hσ)
    (completeER_connected D fiveEnds fiveStarts hL hR (five_complete D hσ)),
    five_betti D hσ, Fintype.card_fin]

end ComparatorFive

/-- The finite BD model of an actual placed literal substitution. -/
theorem literal_actual_rank (S : LengthSubst (Fin 3)) (k : ℕ)
    (hσ : S.σ = substitution k) : finrank ℚ (BDH1 (ofSubst S)) = 4 :=
  literal_model_rank _ k hσ

theorem three_actual_rank (S : LengthSubst (Fin 3)) (k : ℕ) (hk : 1 ≤ k)
    (hσ : S.σ = betaThree k) : finrank ℚ (BDH1 (ofSubst S)) = 3 :=
  three_model_rank _ k hk hσ

theorem five_actual_rank (S : LengthSubst (Fin 5)) (hσ : S.σ = betaFive) :
    finrank ℚ (BDH1 (ofSubst S)) = 5 :=
  five_model_rank _ hσ

/-- Deleting an eventual literal flap is incompatible with the ordered
interior/flap semantics (even when k=1 and 11 is not an interior of σ1). -/
theorem literal_missing21_rejected (D : Data (Fin 3)) (k : ℕ)
    (hσ : D.σ = substitution k) : (2,1) ∈ D.L :=
  literal_complete D k hσ 2 (by decide) 1 (by decide)

theorem exceptional_missing40_rejected (D : Data (Fin 5))
    (hσ : D.σ = betaFive) : (4,0) ∈ D.L :=
  five_complete D hσ 4 (by decide) 0 (by decide)

/-- The finite H3 model vector spaces themselves cannot be linearly isomorphic. -/
theorem no_three_model_equivalence (D E : Data (Fin 3)) (k : ℕ) (hk : 1 ≤ k)
    (hσ : D.σ = substitution k) (hτ : E.σ = betaThree k) :
    ¬ Nonempty (BDH1 D ≃ₗ[ℚ] BDH1 E) := by
  rintro ⟨e⟩
  have h := LinearEquiv.finrank_eq e
  rw [literal_model_rank D k hσ, three_model_rank E k hk hτ] at h
  omega

theorem no_five_model_equivalence (D : Data (Fin 3)) (E : Data (Fin 5))
    (hσ : D.σ = substitution 1) (hτ : E.σ = betaFive) :
    ¬ Nonempty (BDH1 D ≃ₗ[ℚ] BDH1 E) := by
  rintro ⟨e⟩
  have h := LinearEquiv.finrank_eq e
  rw [literal_model_rank D 1 hσ, five_model_rank E hτ] at h
  omega

end Psc.C4FamilyNonconjugacyER
