/- Bind the actual rational edge-length coordinates to degree one
of the ordered tensor algebra, then construct the interval certificate. -/
import C4IntervalLabels
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Psc.C4DegreeOneBinding
open Function Polynomial Module Matrix
open Psc.C4TensorSpectrum Psc.C4TruncatedTop Psc.C4WordLift
open Psc.C4CollaredSpectrum Psc.C4WordOperators Psc.C4IntervalLabels
open Psc.PeriodicPartnerGradedLift Psc.PeriodicPartnerStackWordRigidity
open Psc.C4StackPathBinding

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

section Certificate
variable {C : Type} [Fintype C] [DecidableEq C]
variable (σ : Fin 3→List (Fin 3)) (f : C→List C) (g : E→List E)
variable (center : C→Fin 3) (stack : C→List E)
variable (vectors : E→Fin 3→ℚ)

/-- Actual path commutation and additive physical-coordinate equations
are enough for word separation. All higher-degree label witnesses are
constructed by the checked coherent ordered-word algebra. -/
theorem certificate_of_literal_maps
    (hraw : ∀ c,(f c).map center=σ (center c))
    (hstack : ∀ c,(f c).flatMap stack=(stack c).flatMap g)
    (hvec : ∀ e,((g e).map vectors).sum=(wordMatrix σ)*ᵥ(vectors e))
    (hwhole : ∀ c,((stack c).map vectors).sum=letterVec (center c))
    (hi : Irreducible (wordMatrix σ).charpoly)
    (hn : 1 < |(wordMatrix σ).det|)
    (hc : ∀ d≥2,IsCoprime (wordMatrix f).charpoly
      (tensorPower (wordMatrix σ) d).charpoly)
    (hs : ∀ d≥2,IsCoprime (wordMatrix g).charpoly
      (tensorPower (wordMatrix σ) d).charpoly)
    (u v : List (Fin 3)) (l r : List C)
    (hl : l.flatMap (fun c=>[center c])=u)
    (hr : r.flatMap (fun c=>[center c])=v)
    (hshared : l.flatMap stack=r.flatMap stack) :
    Nonempty (IntervalCertificate u v) := by
  classical
  let M := wordMatrix σ
  let br : Fin 3→C4TruncatedTop.Trunc 1 := fun a=>labelOne (letterVec a)
  let bc : C→C4TruncatedTop.Trunc 1 := fun c=>labelOne (letterVec (center c))
  let bs : E→C4TruncatedTop.Trunc 1 := fun e=>labelOne (vectors e)
  have hraw' (c : C) :
      (f c).flatMap (fun c=>[center c])=([center c] : List (Fin 3)).flatMap σ := by
    rw [← List.map_eq_flatMap,List.flatMap_singleton]
    exact hraw c
  have hbr : Good M σ 1 br := good_of_additive M σ letterVec (raw_additive σ)
  have hbc : Good M f 1 bc := by
    apply good_of_additive M f (letterVec ∘ center)
    intro c
    rw [← List.map_map,hraw,raw_additive]
    rfl
  have hbs : Good M g 1 bs := good_of_additive M g vectors hvec
  have hbraw (c : C) : pathProduct br ([center c] : List (Fin 3))=bc c := by
    simp [pathProduct,br,bc]
  have hbstack (c : C) : pathProduct bs (stack c)=bc c := by
    change pathProduct (fun e=>labelOne (vectors e)) (stack c)=_
    rw [path_labelOne,hwhole]
  have hcr (d : ℕ) (hd : 2≤d) :
      IsCoprime (edgeOp ℚ σ).charpoly (tensorPower M d).charpoly := by
    rw [edgeOp_charpoly]
    apply tensor_coprime M hi hn _ ?_ d hd
    intro L _ _ z hz
    exact Or.inl hz
  have hcc (d : ℕ) (hd : 2≤d) :
      IsCoprime (edgeOp ℚ f).charpoly (tensorPower M d).charpoly := by
    rw [edgeOp_charpoly]
    exact hc d hd
  have hcs (d : ℕ) (hd : 2≤d) :
      IsCoprime (edgeOp ℚ g).charpoly (tensorPower M d).charpoly := by
    rw [edgeOp_charpoly]
    exact hs d hd
  exact certificate_of_bases M σ f g (fun c=>[center c]) stack hraw' hstack
    br bc bs hbr hbc hbs raw_label hbraw hbstack hcr hcc hcs u v l r hl hr hshared
end Certificate
end Psc.C4DegreeOneBinding
