import C4WordLift
import C4WordOperators
import C4StrictDefectWall
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Psc.C4IntervalLabels
open Function Polynomial Module MonoidAlgebra
open Psc.C4TruncatedTop Psc.C4WordLift
open Psc.PeriodicPartnerStackWordRigidity Psc.PeriodicPartnerGradedLift
-- Verbatim source: archive/2026-12-07/c4-literal-interval-closure/C4IntervalLabels.lean SHA256 20b23fd5f8831d39a7b9ab2019d804bc5090b07430706f467f0eb2632abe2577
/-- A ring homomorphism preserves literal path products even across
different universe levels. -/
theorem product_q {E : Type*} (n : ℕ) (g : E→C4TruncatedTop.PolyWord)
    (p : List E) :
    q n (pathProduct g p)=pathProduct (fun e=>q n (g e)) p := by
  induction p with
  | nil => exact map_one _
  | cons e p ih =>
    simp only [pathProduct,List.map_cons,List.prod_cons,map_mul] at ih ⊢
    rw [ih]


end Psc.C4IntervalLabels

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Psc.C4DegreeOneBinding
open Function Polynomial Module Matrix
open Psc.C4TensorSpectrum Psc.C4TruncatedTop Psc.C4WordLift
open Psc.C4CollaredSpectrum Psc.C4WordOperators Psc.C4IntervalLabels
open Psc.PeriodicPartnerGradedLift Psc.PeriodicPartnerStackWordRigidity
-- Verbatim source: archive/2026-12-07/c4-literal-interval-closure/C4DegreeOneBinding.lean SHA256 41c28568f50a2fa4d44ffd813b8532664ff985e4a21c20d2923ffa3910e64642
def letterVec (a : Fin 3) : Fin 3→ℚ := Pi.single a 1

/-- Degree-one ordered indices contain exactly one raw letter and a
unique empty suffix. No linear-coordinate identification is assumed. -/
def liftVec : (Fin 3→ℚ)→ₗ[ℚ](TensorIndex 1→ℚ) where
  toFun x i:=x i.1
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem tensor_one_action (M : Matrix (Fin 3) (Fin 3) ℚ) (v : Fin 3→ℚ) :
    (tensorPower M 1).toLin' (liftVec v)=liftVec (M *ᵥ v) := by
  funext i
  change (∑ j : Fin 3 × Unit,
    (M i.1 j.1*(1 : Matrix Unit Unit ℚ) i.2 j.2)*v j.1)=
    ∑ j : Fin 3,M i.1 j*v j
  rw [Fintype.sum_prod_type]
  have hunit : (1 : Matrix Unit Unit ℚ) i.2 ()=1 := by
    rw [show i.2=() from @Subsingleton.elim Unit inferInstance i.2 ()]
    simp
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_unique]
  change M i.1 x*(1 : Matrix Unit Unit ℚ) i.2 ()*v x=M i.1 x*v x
  rw [hunit,mul_one]

theorem sum_letterVec (w : List (Fin 3)) (i : Fin 3) :
    ((w.map letterVec).sum) i=(w.count i:ℚ) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,List.sum_cons,Pi.add_apply,ih]
    by_cases he : a=i
    · subst a
      rw [List.count_cons_self,Nat.cast_add,Nat.cast_one]
      simp [letterVec,add_comm]
    · rw [List.count_cons_of_ne he]
      simp [letterVec,Pi.single_apply,he,Ne.symm he]

theorem raw_additive (σ : Fin 3→List (Fin 3)) (a : Fin 3) :
    ((σ a).map letterVec).sum=(wordMatrix σ)*ᵥ(letterVec a) := by
  funext i
  rw [sum_letterVec,letterVec,Matrix.mulVec_single_one]
  rfl

theorem embed_letter (a : Fin 3) :
    embed 1 (liftVec (letterVec a))=MonoidAlgebra.single (FreeMonoid.of a) 1 := by
  classical
  change (∑ i : Fin 3 × Unit, (letterVec a i.1) •
    MonoidAlgebra.single (FreeMonoid.ofList (i.1::[])) (1:ℚ))=_
  rw [Fintype.sum_prod_type]
  simp [letterVec,Pi.single_apply,eq_comm]

noncomputable def labelOne (v : Fin 3→ℚ) : C4TruncatedTop.Trunc 1 :=
  1+top 1 (liftVec v)

theorem raw_label (a : Fin 3) :
    q 1 (1+MonoidAlgebra.single (FreeMonoid.of a) 1)=labelOne (letterVec a) := by
  change q 1 (1+MonoidAlgebra.single (FreeMonoid.of a) 1)=
    1+q 1 (embed 1 (liftVec (letterVec a)))
  rw [embed_letter,map_add,map_one]

theorem lift_sum {E : Type*} (v : E→Fin 3→ℚ) (p : List E) :
    ((p.map (fun e=>liftVec (v e))).sum)=liftVec ((p.map v).sum) := by
  induction p with
  | nil => simp
  | cons e p ih => simp only [List.map_cons,List.sum_cons,ih,map_add]

/-- Constant-one degree-one labels multiply by adding the literal
coordinate vectors. This includes the empty path. -/
theorem path_labelOne {E : Type*} (v : E→Fin 3→ℚ) (p : List E) :
    pathProduct (fun e=>labelOne (v e)) p=labelOne ((p.map v).sum) := by
  have hunit : pathProduct (fun _ : E=>(1:C4TruncatedTop.Trunc 1)) p=1 := by
    induction p with
    | nil => rfl
    | cons e p ih =>
      change 1*pathProduct (fun _ : E=>(1:C4TruncatedTop.Trunc 1)) p=1
      rw [ih,mul_one]
  have he := pathProduct_add_correction (fun _ : E=>(1:C4TruncatedTop.Trunc 1))
    (fun e=>liftVec (v e)) (top 1)
    (fun _ _=>one_mul _) (fun _ _=>mul_one _) (top_square_zero 1 (by omega)) p
  change pathProduct (fun e=>1+top 1 (liftVec (v e))) p=_
  rw [he,hunit,lift_sum]
  rfl

variable {E : Type} [Fintype E] [DecidableEq E]

theorem good_of_additive (M : Matrix (Fin 3) (Fin 3) ℚ) (f : E→List E)
    (v : E→Fin 3→ℚ) (h : ∀ e,((f e).map v).sum=M*ᵥ(v e)) :
    Good M f 1 (fun e=>labelOne (v e)) := by
  apply degreeOne_good M f (fun e=>liftVec (v e))
  intro e
  rw [lift_sum,h,tensor_one_action]


end Psc.C4DegreeOneBinding
