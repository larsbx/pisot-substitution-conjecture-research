/- Bind the integral cofactor, powered raw incidence, actual ordered
zero-return children, and the first-defect wall. Construct the carrier
length substitution rather than permitting an unrelated count matrix. -/
import C4IntegralCofactor
import C4ActualPeriodicCounting
import Mathlib.Data.List.Count

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Psc.C4PoweredStrictCofactor

open Function Set Polynomial Matrix Module
open Psc.Binomial Psc.Incidence Psc.StrictSystem
open Psc.ParikhIntertwiner Psc.ParikhRank
open Psc.C4CollaredSpectrum Psc.C4WordOperators Psc.C4StrictLiteralBinding
open Psc.C4IntegralCofactor Psc.C4ActualPeriodicCounting Psc.C4PeriodicForkGate
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerEvenTails Psc.PeriodicPartnerGradedLift

variable {C : Finset Psc.C4StrictLiteralBinding.Pair}

/-- The actual powered length-substitution incidence is the
P-th matrix power, from the source's literal iterate count. -/
theorem powered_incidence (S : LengthSubst (Fin 3)) (P : ℕ) :
    (S.pow P).incidence = S.incidence^P := by
  ext b a
  exact count_iterWord (L:=S) P a b

/-- The powered substitution of the geometric length record is
the same substitution as the literal word power. -/
theorem powered_words (S : LengthSubst (Fin 3)) (P : ℕ) :
    (S.pow P).σ = Psc.Binomial.power S.σ P := rfl

theorem powered_wordMatrix (S : LengthSubst (Fin 3)) (P : ℕ) :
    wordMatrix (S.pow P).σ = (wordMatrix S.σ)^P := by
  change ((S.pow P).incidence.map (Nat.cast : ℕ → ℚ)) =
    (S.incidence.map (Nat.cast : ℕ → ℚ))^P
  rw [powered_incidence]
  exact map_pow ((Nat.castRingHom ℚ).mapMatrix) _ _

/-- The nonunit hypothesis transfers to every positive power;
irreducibility of the powered incidence is kept explicit. -/
theorem powered_nonunit (S : LengthSubst (Fin 3)) (P : ℕ) (hP : 0<P)
    (hn : 1< |(wordMatrix S.σ).det|) :
    1< |(wordMatrix (S.pow P).σ).det| := by
  rw [powered_wordMatrix, Matrix.det_pow, abs_pow]
  exact one_lt_pow₀ hn hP.ne'

private theorem sum_map_flatMap {A B : Type*}
    (w : List A) (f : A → List B) (g : B → ℝ) :
    ((w.flatMap f).map g).sum = (w.map fun a => ((f a).map g).sum).sum := by
  induction w with
  | nil => simp
  | cons a w ih => simp [List.flatMap_cons, ih]

variable (T : LengthSubst (Fin 3)) (h : StrictSystem T.σ C)

/-- A carrier tile has the positive physical length of its top
word. Literal child concatenation supplies its eigen-equation,
so the periodic classification applies to this exact carrier. -/
def carrier : LengthSubst (States C) where
  σ := children h
  ne_nil := child_nonempty h T.ne_nil
  ℓ p := (p.val.1.map T.ℓ).sum
  ℓ_pos p := T.sum_pos (h.isBlock p p.property).1
  β := T.β
  eigen p := by
    rw [← sum_map_flatMap, child_top h]
    exact sum_flatMap (L:=T) p.val.1

include h in
theorem carrier_nonempty : Nonempty (States C) := by
  obtain ⟨p,hp⟩ := h.nonempty
  exact ⟨⟨p,hp⟩⟩

/-- Each literal child is counted with its multiplicity, including
repeated occurrences. Map the subtype list to its exact red list. -/
theorem carrier_incidence :
    (carrier T h).incidence = Nc (h.toChildSystem T.ne_nil) := by
  ext i j
  change @List.count (States C) instBEqOfDecidableEq i (children h j) =
    (Psc.Reduction.red (Psc.Binomial.subst T.σ j.val.1)
      (Psc.Binomial.subst T.σ j.val.2)).count i.val
  rw [← children_literal h j]
  simp only [List.count, List.countP_map]
  congr 1
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_def,beq_iff_eq,Subtype.ext_iff]

/-- Exactly the operator consumed by the literal leading-defect wall. -/
theorem carrier_edge_charpoly :
    (edgeOp ℚ (children h)).charpoly =
      ((carrier T h).incidence.map (Nat.cast : ℕ → ℚ)).charpoly := by
  rw [edgeOp_charpoly]
  rfl

/-- The actual powered/literal count matrix has a monic integral
cofactor, also identified with the rational Parikh kernel. -/
theorem carrier_cofactor (hi : Irreducible (wordMatrix T.σ).charpoly) :
    ∃ f : ℤ[X], f.Monic ∧
      ((carrier T h).incidence.map (Nat.cast : ℕ → ℤ)).charpoly =
        (T.incidence.map (Nat.cast : ℕ → ℤ)).charpoly * f ∧
      f.map (Int.castRingHom ℚ) =
        (Psc.KernelCofactor.kerRestrict (pcQ_ncQ (h.toChildSystem T.ne_nil))).charpoly := by
  rw [carrier_incidence T h]
  exact integral_kernel_cofactor (h.toChildSystem T.ne_nil) hi
    (h.toChildSystem_top_ne_nil T.ne_nil) (h.toChildSystem_nonempty T.ne_nil)

/-- There is no finite uniform real upper bound on the literal
trace surplus in a nonunit irreducible strict system. The cofactor
trace and Kronecker steps are derived, not a premise named TT. -/
theorem carrier_surplus_unbounded (hi : Irreducible (wordMatrix T.σ).charpoly)
    (hn : 1< |(wordMatrix T.σ).det|) (K : ℝ) :
    ∃ n : ℕ, 0<n ∧ (((carrier T h).incidence^n).trace : ℝ) >
      ((T.incidence^n).trace : ℝ) + K := by
  obtain ⟨f,hf,hfactor,_⟩ := carrier_cofactor T h hi
  by_contra! hb
  apply literal_refutes_support h hi hn
  intro L _ _ z hz
  rw [carrier_edge_charpoly T h] at hz
  exact support_of_surplus T.incidence (carrier T h).incidence f hf hfactor K hb z hz

/-- The trace difference is against raw P*n, not raw n. -/
theorem powered_surplus_unbounded (S : LengthSubst (Fin 3)) (P : ℕ)
    (hP : 0<P) (strict : StrictSystem (S.pow P).σ C)
    (hi : Irreducible (wordMatrix (S.pow P).σ).charpoly)
    (hn : 1< |(wordMatrix S.σ).det|) (K : ℝ) :
    ∃ n : ℕ, 0<n ∧ (((carrier (S.pow P) strict).incidence^n).trace : ℝ) >
      ((S.incidence^(P*n)).trace : ℝ) + K := by
  obtain ⟨n,hn',hs⟩ := carrier_surplus_unbounded (S.pow P) strict hi
    (powered_nonunit S P hP hn) K
  refine ⟨n,hn',?_⟩
  rw [powered_incidence, ← pow_mul] at hs
  exact hs

end Psc.C4PoweredStrictCofactor
