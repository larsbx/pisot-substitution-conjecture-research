/- The odd defect is a quotient of the actual Parikh kernel.
Use the ordered double cover and canonical signed normalization. -/
import C4RawLiteralCarrier
import C4PoweredStrictCofactor

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Psc.C4SwapOddCofactor
open Function Matrix Module
open Psc.Binomial Psc.Incidence Psc.ParikhIntertwiner Psc.ParikhRank Psc.SignedCocycle
open Psc.C4RawLeadingDefect Psc.C4RawLiteralCarrier Psc.C4TensorSpectrum
open Psc.C4CollaredSpectrum Psc.C4StrictLiteralBinding Psc.C4WordOperators
open Psc.C4PoweredStrictCofactor Psc.C4StrictDefectWall Psc.C4SpectrumCore
open Psc.KernelCofactor Psc.StrictSystem
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerGradedLift

variable (S : ChildSystem Letter) (P : Normalisation S)

def swapState (p : State S) : State S := ⟨p.val.swap,P.swap_mem _ p.property⟩

theorem swap_involutive : Involutive (swapState S P) := by
  intro p
  apply Subtype.ext
  exact Prod.swap_swap p.val

def J : (State S → ℚ) →ₗ[ℚ] (State S → ℚ) where
  toFun x p := x (swapState S P p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem J_involutive (x : State S → ℚ) : J S P (J S P x) = x := by
  funext p
  exact congrArg x (swap_involutive S P p)

theorem J_basis (p : State S) :
    J S P (Pi.basisFun ℚ (State S) p) = Pi.basisFun ℚ (State S) (swapState S P p) := by
  classical
  funext q
  have he : swapState S P q = p ↔ q = swapState S P p := by
    constructor
    · intro h
      rw [← swap_involutive S P q, h]
    · intro h
      rw [h, swap_involutive S P p]
  simp [J,Pi.basisFun_apply,Pi.single_apply,he]

/-- Literal raw incidence commutes with actual ordered swap. -/
theorem J_commutes (x : State S → ℚ) : J S P ((NcQ S).toLin' x) =
    (NcQ S).toLin' (J S P x) := by
  have he : (J S P).comp (NcQ S).toLin' = (NcQ S).toLin'.comp (J S P) := by
    apply (Pi.basisFun ℚ (State S)).ext
    intro p
    simp only [LinearMap.comp_apply,J_basis]
    funext q
    change ((NcQ S) *ᵥ (Pi.basisFun ℚ (State S) p)) (swapState S P q) =
      ((NcQ S) *ᵥ (Pi.basisFun ℚ (State S) (swapState S P p))) q
    rw [Pi.basisFun_apply,Pi.basisFun_apply,Matrix.mulVec_single_one,Matrix.mulVec_single_one]
    change ((S.children p.val).count q.val.swap : ℚ) = ((S.children p.val.swap).count q.val : ℚ)
    rw [P.children_swap _ p.property, ← List.count_map_of_injective _ _ Prod.swap_injective q.val.swap,
      Prod.swap_swap]
  exact LinearMap.congr_fun he x

theorem parikh_even (hbal : ∀ p∈S.C,Equiv1 p.1 p.2) (x : State S → ℚ) :
    (PcQ S).mulVecLin (J S P x) = (PcQ S).mulVecLin x := by
  have he : (PcQ S).mulVecLin.comp (J S P) = (PcQ S).mulVecLin := by
    apply (Pi.basisFun ℚ (State S)).ext
    intro p
    simp only [LinearMap.comp_apply,J_basis]
    funext a
    change ((PcQ S) *ᵥ (Pi.basisFun ℚ (State S) (swapState S P p))) a =
      ((PcQ S) *ᵥ (Pi.basisFun ℚ (State S) p)) a
    rw [Pi.basisFun_apply,Pi.basisFun_apply,Matrix.mulVec_single_one,Matrix.mulVec_single_one]
    change (p.val.2.count a : ℚ) = (p.val.1.count a : ℚ)
    exact_mod_cast (hbal _ p.property a).symm
  exact LinearMap.congr_fun he x

noncomputable def D (d : ℕ) : (State S → ℚ) →ₗ[ℚ] (TensorIndex d → ℚ) :=
  rawMap (fun p : State S => p.val.1) (fun p => p.val.2) d

theorem defect_odd (d : ℕ) (x : State S → ℚ) : D S d (J S P x) = -D S d x := by
  have he : (D S d).comp (J S P) = -D S d := by
    apply (Pi.basisFun ℚ (State S)).ext
    intro p
    simp only [LinearMap.comp_apply,J_basis,LinearMap.neg_apply,D,rawMap_basis]
    exact defect_swap d _ _
  exact LinearMap.congr_fun he x

def evenProject : (State S → ℚ) →ₗ[ℚ] (State S → ℚ) :=
  (1/2 : ℚ) • (LinearMap.id + J S P)

def oddProject : (State S → ℚ) →ₗ[ℚ] (State S → ℚ) :=
  (1/2 : ℚ) • (LinearMap.id - J S P)

theorem project_sum (x : State S → ℚ) : evenProject S P x + oddProject S P x = x := by
  funext p
  change (1/2:ℚ)*(x p+x (swapState S P p))+(1/2:ℚ)*(x p-x (swapState S P p))=x p
  ring

theorem even_fixed (x : State S → ℚ) : J S P (evenProject S P x) = evenProject S P x := by
  simp only [evenProject,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply,
    map_smul,map_add,J_involutive,add_comm]

theorem odd_negated (x : State S → ℚ) : J S P (oddProject S P x) = -oddProject S P x := by
  simp only [oddProject,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,
    map_smul,map_sub,J_involutive]
  funext p
  change (1/2:ℚ)*((J S P x) p-x p) = -((1/2:ℚ)*(x p-(J S P x) p))
  ring

theorem odd_commutes (x : State S → ℚ) :
    oddProject S P ((NcQ S).toLin' x) = (NcQ S).toLin' (oddProject S P x) := by
  simp only [oddProject,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,
    map_smul,map_sub,J_commutes]

theorem odd_parikh_zero (hbal : ∀ p∈S.C,Equiv1 p.1 p.2) (x : State S → ℚ) :
    (PcQ S).mulVecLin (oddProject S P x) = 0 := by
  simp [oddProject,map_smul,map_sub,parikh_even S P hbal]

theorem even_defect_zero (d : ℕ) (x : State S → ℚ) : D S d (evenProject S P x) = 0 := by
  simp [evenProject,map_smul,map_add,defect_odd S P]

theorem odd_defect (d : ℕ) (x : State S → ℚ) : D S d (oddProject S P x) = D S d x := by
  simp only [oddProject,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,
    map_smul,map_sub,defect_odd S P]
  funext i
  change (1/2:ℚ)*((D S d x) i - -(D S d x) i) = D S d x i
  ring

def oddKer (hbal : ∀ p∈S.C,Equiv1 p.1 p.2) :
    (State S → ℚ) →ₗ[ℚ] LinearMap.ker (PcQ S).mulVecLin :=
  (oddProject S P).codRestrict _ (fun x=>LinearMap.mem_ker.mpr (odd_parikh_zero S P hbal x))

noncomputable def Dker (d : ℕ) : LinearMap.ker (PcQ S).mulVecLin →ₗ[ℚ] (TensorIndex d → ℚ) :=
  (D S d).comp (LinearMap.ker (PcQ S).mulVecLin).subtype

theorem Dker_odd (hbal : ∀ p∈S.C,Equiv1 p.1 p.2) (d : ℕ) (x : State S → ℚ) :
    Dker S d (oddKer S P hbal x) = D S d x :=
  odd_defect S P d x

include P in
theorem Dker_ne (hbal : ∀ p∈S.C,Equiv1 p.1 p.2) (d : ℕ) (hne : D S d ≠ 0) :
    Dker S d ≠ 0 := by
  intro h
  apply hne
  apply LinearMap.ext
  intro x
  have he := Dker_odd S P hbal d x
  rw [h,LinearMap.zero_apply] at he
  exact he.symm

/-- No coprimality between incidence and cofactor is assumed. -/
theorem Dker_intertwines (d : ℕ)
    (hQ : ∀ x, D S d ((NcQ S).toLin' x) = (tensorPower (incQ S) d).toLin' (D S d x)) :
    ∀ x, Dker S d (kerRestrict (pcQ_ncQ S) x) =
      (tensorPower (incQ S) d).toLin' (Dker S d x) :=
  fun x => hQ x.val

section Normalized

def signedLift : (P.Rep → ℚ) →ₗ[ℚ] (State S → ℚ) where
  toFun := P.lift
  map_add' x y := by
    funext p
    by_cases h : p.val∈P.R
    · simp [Normalisation.lift,Normalisation.anti,h]
    · have h' := (P.cover _ p.property).resolve_left h
      simp [Normalisation.lift,Normalisation.anti,h,h',add_comm]
  map_smul' a x := by
    funext p
    by_cases h : p.val∈P.R
    · simp [Normalisation.lift,Normalisation.anti,h]
    · have h' := (P.cover _ p.property).resolve_left h
      simp [Normalisation.lift,Normalisation.anti,h,h']

theorem lift_odd (x : P.Rep → ℚ) : J S P (signedLift S P x) = -signedLift S P x := by
  funext p
  change P.anti x p.val.swap = -P.anti x p.val
  rcases P.cover p.val p.property with h | h
  · rw [P.anti_rep x ⟨p.val,h⟩,P.anti_swap_rep x ⟨p.val,h⟩]
  · rw [P.anti_rep x ⟨p.val.swap,h⟩]
    have hs := P.anti_swap_rep x ⟨p.val.swap,h⟩
    change P.anti x p.val.swap.swap = -x ⟨p.val.swap,h⟩ at hs
    rw [Prod.swap_swap] at hs
    rw [hs,neg_neg]

theorem lift_injective : Injective (signedLift S P) := by
  intro x y h
  funext i
  have he := congrFun h ⟨i.val,P.sub i.property⟩
  exact (P.anti_rep x i).symm.trans (he.trans (P.anti_rep y i))

/-- Every genuinely odd raw vector is exactly the signed representative
lift. The whole Parikh kernel need not be odd. -/
theorem lift_onto_odd (v : State S → ℚ) (hv : J S P v = -v) :
    ∃ x : P.Rep → ℚ, signedLift S P x = v := by
  let x : P.Rep → ℚ := fun i => v ⟨i.val,P.sub i.property⟩
  refine ⟨x,?_⟩
  funext p
  change P.anti x p.val = v p
  rcases P.cover p.val p.property with h | h
  · exact P.anti_rep x ⟨p.val,h⟩
  · have he := congrFun hv p
    change v (swapState S P p) = -v p at he
    have hs : p.val = (p.val.swap).swap := (Prod.swap_swap p.val).symm
    rw [hs,P.anti_swap_rep x ⟨p.val.swap,h⟩]
    change -v (swapState S P p) = v p
    rw [he,neg_neg]

theorem lift_intertwines (x : P.Rep → ℚ) :
    (NcQ S).toLin' (signedLift S P x) =
      signedLift S P ((P.Ssign.map (Int.cast : ℤ → ℚ)).toLin' x) := by
  funext T
  change ((Nc S).map (Nat.cast : ℕ → ℚ) *ᵥ P.lift x) T =
    P.anti (P.Ssign.map (Int.cast : ℤ → ℚ) *ᵥ x) T.val
  rw [P.mulVec_lift]
  by_cases h : T.val∈P.R
  · rw [P.anti_rep _ ⟨T.val,h⟩]
    simp [Matrix.mulVec,dotProduct,P.ssign_cast]
  · have h' := (P.cover T.val T.property).resolve_left h
    rw [Normalisation.anti,dite_eq_right h,dite_eq_left h']
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,P.ssign_cast,Prod.swap_swap,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

def signedKer (hbal : ∀ p∈S.C,Equiv1 p.1 p.2) :
    (P.Rep → ℚ) →ₗ[ℚ] LinearMap.ker (PcQ S).mulVecLin :=
  (signedLift S P).codRestrict _ (fun x => by
    apply LinearMap.mem_ker.mpr
    have he := parikh_even S P hbal (signedLift S P x)
    rw [lift_odd,map_neg] at he
    have hh : (PcQ S).mulVecLin (signedLift S P x) =
        -(PcQ S).mulVecLin (signedLift S P x) := he.symm
    funext a
    have h := congrFun hh a
    change ((PcQ S).mulVecLin (signedLift S P x)) a = -((PcQ S).mulVecLin (signedLift S P x)) a at h
    change ((PcQ S).mulVecLin (signedLift S P x)) a = 0
    linarith)

theorem signedKer_intertwines (hbal : ∀ p∈S.C,Equiv1 p.1 p.2) (x : P.Rep → ℚ) :
    kerRestrict (pcQ_ncQ S) (signedKer S P hbal x) =
      signedKer S P hbal ((P.Ssign.map (Int.cast : ℤ → ℚ)).toLin' x) := by
  apply Subtype.ext
  exact lift_intertwines S P x

theorem signedKer_inj (hbal : ∀ p∈S.C,Equiv1 p.1 p.2) :
    Injective (signedKer S P hbal) :=
  fun _ _ h => lift_injective S P (congrArg Subtype.val h)

/-- One representative and its swap contribute twice the defect. -/
theorem defect_lift (d : ℕ) (x : P.Rep → ℚ) :
    D S d (signedLift S P x) =
      2 • rawMap (fun p : P.Rep => p.val.1) (fun p => p.val.2) d x := by
  classical
  simp only [D,rawMap,Psc.C4StrictLeadingDefect.columnMap,Module.Basis.constr_apply_fintype,
    Pi.basisFun_equivFun]
  change (∑ p : State S, P.anti x p.val • defect d p.val.1 p.val.2) =
    (2:ℕ) • (∑ p : P.Rep, x p • defect d p.val.1 p.val.2)
  rw [P.sum_state (fun p => P.anti x p • defect d p.1 p.2),Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [P.anti_rep x p,P.anti_swap_rep x p]
  change x p • defect d p.val.1 p.val.2 + (-x p) • defect d p.val.2 p.val.1 = _
  rw [defect_swap d p.val.1 p.val.2]
  funext i
  simp [Pi.smul_apply,smul_eq_mul]
  ring

end Normalized

section Actual
variable {B : Finset Pair} (T : LengthSubst Letter) (h : StrictSystem T.σ B)
local notation "A" => h.toChildSystem T.ne_nil

theorem actual_edgeOp :
    edgeOp ℚ (children h) = (NcQ A).toLin' := by
  have hm : wordMatrix (children h) = NcQ A := by
    change (carrier T h).incidence.map (Nat.cast : ℕ → ℚ) = _
    rw [carrier_incidence T h]
    rfl
  rw [← Matrix.toLin'_toMatrix' (edgeOp ℚ (children h))]
  congr 1
  exact (edgeOp_matrix (children h)).trans hm

/-- Actual odd cofactor map at the raw first degree. -/
theorem actual_odd_first (hswap : ∀ p∈B,p.swap∈B) :
    ∃ d : ℕ, 2≤d ∧
      Lower (fun p : State A=>p.val.1) (fun p=>p.val.2) d ∧
      Dker A d ≠ 0 ∧
      ∀ x,Dker A d (kerRestrict (pcQ_ncQ A) x) =
        (tensorPower (wordMatrix T.σ) d).toLin' (Dker A d x) := by
  classical
  let P := h.lexNormOf T.ne_nil hswap
  obtain ⟨d,hd,hlo,hne,hQ⟩ := literal_first h
  have hQ' : ∀ x,D A d ((NcQ A).toLin' x) =
      (tensorPower (incQ A) d).toLin' (D A d x) := by
    intro x
    rw [← actual_edgeOp T h]
    exact hQ x
  exact ⟨d,hd,hlo,Dker_ne A P (h.toChildSystem_equiv1 T.ne_nil) d hne,
    Dker_intertwines A d hQ'⟩

end Actual
end Psc.C4SwapOddCofactor
